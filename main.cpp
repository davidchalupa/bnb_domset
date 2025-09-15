/*
 * A simple branch and bound solver for the minimum dominating set problem.
 */

#include <algorithm>
#include <climits>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdint>

class Graph {
private:
    Graph(size_t n, size_t m_declared) : n_(n), m_(m_declared), adj_(n) {}
    size_t n_;
    size_t m_;
    std::vector<std::vector<int>> adj_;

public:
    static std::shared_ptr<Graph> loadFromFile(const std::string &filename) {
        std::ifstream ifs(filename);
        if (! ifs) {
            throw std::runtime_error("Could not open file: " + filename);
        }

        size_t nVertices = 0;
        size_t declaredEdges = 0;
        std::string line;

        auto trim = [](const std::string& s) -> std::string {
            const char* ws = " \t\n\r\f\v";
            const auto start = s.find_first_not_of(ws);
            if (start == std::string::npos) return "";
            const auto end = s.find_last_not_of(ws);
            return s.substr(start, end - start + 1);
        };

        bool header_found = false;
        while (std::getline(ifs, line)) {
            line = trim(line);
            if (line.empty()) continue;
            if (line.front() == 'p' || line.front() == 'P') {
                std::istringstream iss(line);
                std::string token, type;
                // scanning for 'p' and 'edge'
                iss >> token;
                iss >> type;
                if (type != "edge") {
                    throw std::runtime_error("Expected 'edge' after 'p' in header, got: " + type);
                }
                if (! (iss >> nVertices >> declaredEdges)) {
                    throw std::runtime_error("Malformed header: expected two integers after 'p edge'");
                }
                header_found = true;
                break;
            }
        }
        if (! header_found) {
            throw std::runtime_error("Header line starting with 'p edge' not found.");
        }

        auto g = std::shared_ptr<Graph>(new Graph(nVertices, declaredEdges));
        size_t edges_read = 0;
        while (std::getline(ifs, line)) {
            line = trim(line);
            if (line.empty()) {
                continue;
            }
            if (line.front() == 'e' || line.front() == 'E') {
                std::istringstream iss(line);
                std::string token;

                int v1, v2;
                iss >> token;
                if (!(iss >> v1 >> v2)) {
                    throw std::runtime_error("Malformed edge line: " + line);
                }
                if (v1 < 1 || v1 > static_cast<int>(nVertices) || v2 < 1 || v2 > static_cast<int>(nVertices)) {
                    throw std::runtime_error("Vertex index out of range in line: " + line);
                }
                
                const size_t a = static_cast<size_t>(v1 - 1);
                const size_t b = static_cast<size_t>(v2 - 1);
                g->adj_[a].emplace_back(static_cast<int>(b));
                if (a != b) {
                    g->adj_[b].emplace_back(static_cast<int>(a));
                }
                
                edges_read++;
            }
        }

        for (auto &nbrs : g->adj_) {
            std::sort(nbrs.begin(), nbrs.end());
            nbrs.erase(std::unique(nbrs.begin(), nbrs.end()), nbrs.end());
        }

        size_t undirected_count = 0;
        for (size_t i = 0; i < g->n_; i++) {
            for (int nb : g->adj_[i]) {
                if (static_cast<size_t>(nb) > i) {
                    undirected_count++;
                }
                else if (static_cast<size_t>(nb) == i) {
                    // self-loop is counted only once
                    // ToDo: self-loop might possibly be needed to be excluded for some cases
                    undirected_count++; 
                }
            }
        }
        g->m_ = undirected_count;

        return g;
    }

    size_t numVertices() const noexcept {
        return n_;
    }
    size_t numEdges() const noexcept {
        return m_;
    }
    const std::vector<std::vector<int>>& adjacency() const noexcept {
        return adj_;
    }

    void printAdjacency(std::ostream& out = std::cout) const {
        for (size_t i = 0; i < n_; ++i) {
            out << (i + 1) << ":";
            for (int nb : adj_[i]) out << ' ' << (nb + 1);
            out << '\n';
        }
    }
};

/*
 * This is a solver class that enables solving of the dominating set problem using a simple branch and bound.
 * Optionally, it can also use advanced pruning.
 */
class DominatingSetSolver {
private:
    std::shared_ptr<Graph> g_;
    size_t n_;

    // a closed neighborhood contains both the neighbors and the vertex itself
    // this holds closed neighborhoods for all vertices 
    std::vector<std::vector<int>> closed_neighborhoods_;
    // 0/1 flag per vertex whether it is dominated or not
    std::vector<bool> dominated_;
    // best solution found so far, as a vector of vertex indices
    std::vector<int> best_solution_;
    int best_size_ = INT_MAX;

    // if true, then it indicates that we should use pruning by a specific lower bound as well
    bool use_improvement_;

    // logging and verbosity of the logs
    std::ostream& log_;
    int verbosity_;

    // auxiliary counters
    uint64_t nodes_visited_ = 0;
    uint64_t pruned_by_size_ = 0;
    uint64_t pruned_by_lb_ = 0;
    uint64_t best_updates_ = 0;

    // this tracks the highest lower bound found so far
    int global_lb_ = 0;

public:
    DominatingSetSolver(
        std::shared_ptr<Graph> g,
        bool pure = false,
        int verbosity = 0,
        std::ostream& logStream = std::cerr
    ) : g_(std::move(g)),
        n_(g_->numVertices()),
        verbosity_(verbosity),
        log_(logStream) {
        // a flag for whether advanced pruning should be used
        use_improvement_ = ! pure;

        // build lists for the closed neighborhood - sorted, with duplicates excluded
        closed_neighborhoods_.resize(n_);
        const auto &adj = g_->adjacency();
        for (size_t i = 0; i < n_; i++) {
            closed_neighborhoods_[i].emplace_back(static_cast<int>(i));
            for (int nb : adj[i]) {
                closed_neighborhoods_[i].emplace_back(nb);
            }
            std::sort(closed_neighborhoods_[i].begin(), closed_neighborhoods_[i].end());
            closed_neighborhoods_[i].erase(
                std::unique(closed_neighborhoods_[i].begin(), closed_neighborhoods_[i].end()),
                closed_neighborhoods_[i].end()
            );
        }
    }

    std::vector<int> solve() {
        reset_counters();
        
        if (n_ == 0) {
            return {};
        }

        if (verbosity_ >= 1) {
            log_ << "[INFO] Starting greedy initial solution...\n";
        }

        // initial solution with greedy
        best_size_ = greedy_initial_solution(best_solution_);
        
        if (verbosity_ >= 1) {
            log_ << "[INFO] Greedy initial solution size = " << best_size_
                 << ". Vertices (1-based):";
            for (int v : best_solution_) {
                log_ << ' ' << (v + 1);
            }
            log_ << '\n';
        }

        // no vertices are dominated in the beginning
        dominated_.assign(n_, 0);

        if (verbosity_ >= 1) {
            log_ << "[INFO] Starting DFS branch-and-bound"
                 << (use_improvement_ ? " with LB pruning" : " in PURE mode") << "...\n";
        }

        // we start with an empty solution
        // best_size_ from greedy is passed only as a bound for pruning
        int dominated_count = 0;
        std::vector<int> current_solution;

        dfs(current_solution, dominated_count);

        if (verbosity_ >= 1) {
            log_ << "[INFO] Finished. Best size = " << best_size_ << ". Best solution (1-based):";
            for (int v : best_solution_) log_ << ' ' << (v + 1);
            log_ << "\n[INFO] Nodes visited = " << nodes_visited_
                 << ", pruned_by_size = " << pruned_by_size_
                 << ", pruned_by_lb = " << pruned_by_lb_
                 << ", best_updates = " << best_updates_ << '\n';
        }

        return best_solution_;
    }

private:
    void reset_counters() {
        nodes_visited_ = pruned_by_size_ = pruned_by_lb_ = best_updates_ = 0;
    }

    // a simple greedy heuristic for initial upper bound
    // at each step:
    // - pick the vertex whose closed neighborhood newly dominates the most currently
    // undominated vertices
    // - mark them as dominated
    // - repeat until all vertices are covered
    int greedy_initial_solution(std::vector<int>& out_solution) {
        out_solution.clear();

        std::vector<bool> dom(n_, 0);
        int dominated_count = 0;

        while (dominated_count < static_cast<int>(n_)) {
            int best_v = -1;
            int best_cover = -1;

            for (int v = 0; v < static_cast<int>(n_); v++) {
                int cover = 0;
                for (int nb : closed_neighborhoods_[v]) if (!dom[nb]) ++cover;
                if (cover > best_cover) {
                    best_cover = cover;
                    best_v = v;
                }
            }
            
            if (best_v < 0 || best_cover <= 0) {
                break;
            }
            
            out_solution.emplace_back(best_v);
            
            for (int nb : closed_neighborhoods_[best_v]) {
                if (! dom[nb]) {
                    dom[nb] = 1;
                    dominated_count++;
                }
            }
        }
        
        return static_cast<int>(out_solution.size());
    }

    // a cheap admissible lower bound for pruning decisions:
    // - let 'undominated' be remaining vertices and 'max_cover' the maximum number
    // of currently undominated vertices a single vertex can newly dominate
    // we need at least ceil(undominated / max_cover) additional picks (or INF if none can cover anything),
    // for pruning to be safe
    int compute_lower_bound(int dominated_count) {
        // no extra lower bound if we are to use just pure branch and bound
        if (! use_improvement_) {
            return 0;
        }

        int undominated = static_cast<int>(n_) - dominated_count;

        // no undominated vertices, 0 need to be added
        if (undominated <= 0) {
            return 0;
        }

        // this finds the maximum number of currently undominated vertices that addition of any candidate
        // undominated 
        int max_cover = 0;
        for (int v = 0; v < static_cast<int>(n_); v++) {
            // ToDo: it would be safe to skip already-picked vertices for a small speedup, keeping
            // simple for now
            int cover = 0;
            for (int nb : closed_neighborhoods_[v]) {
                if (! dominated_[nb]) {
                    cover++;
                }
            }
            if (cover > max_cover) {
                max_cover = cover;
            }
        }

        // cannot cover anything - infeasible
        if (max_cover <= 0) {
            return INT_MAX / 4;
        }

        // this computes ceil(undominated / max_cover) - the minimum number of additional picks
        int lb = (undominated + max_cover - 1) / max_cover;

        if (verbosity_ >= 2) {
            log_ << "[LB] undominated=" << undominated << " max_cover=" << max_cover << " lb=" << lb << "\n";
        }

        return lb;
    }

    int choose_undominated_vertex() {
        for (int v = 0; v < static_cast<int>(n_); v++) {
            if (! dominated_[v]) {
                return v;
            }
        }

        return -1;
    }

    void log_indent(int depth) {
        for (int i=0; i<depth; i++) {
            log_ << "  ";
        }
    }

    /*
     * The branch and bound code itself, based on depth-first search.
     * - current_solution: contains a list of vertices in the currently evaluated solution
     * - dominated_count: the number of vertices dominated in current_solution
     */
    void dfs(std::vector<int> &current_solution, int dominated_count) {
        nodes_visited_++;
        int depth = static_cast<int>(current_solution.size());

        // if all vertices are dominated and the dominating set is smallest so far, update the best solution
        if (dominated_count == static_cast<int>(n_)) {
            if (current_solution.size() < best_size_) {
                best_size_ = static_cast<int>(current_solution.size());
                best_solution_ = current_solution;
                best_updates_++;
            }
            return;
        }

        // pruning by the current solution size
        // if the current candidate set is already larger than the best found so far, no point in diving deeper
        if (current_solution.size() >= best_size_) {
            pruned_by_size_++;
            return;
         }

        // pruning by a specialized lower bound on how many additional vertices are needed to be dominated
        int lb = compute_lower_bound(dominated_count);

        // report if the global lower bound improves
        if (lb > global_lb_) {
            global_lb_ = lb;
            if (verbosity_ >= 1) {
                log_indent(depth);
                log_ << "[LB-UPDATE] new global lower bound = " << global_lb_ << "\n";
            }
        }

        // this pruning uses 'lb':
        // - an admissible lower bound on how many additional vertices are needed
        //   to dominate all remaining vertices
        // - it relies on 'lb' never overestimating
        // therefore:
        // - (current_solution.size() + lb) = best possible total achievable from this branch
        // if this is >= best_size_, then this subtree cannot produce a strictly better solution,
        // i.e. it is safe to prune
        if (static_cast<int>(current_solution.size()) + lb >= best_size_) {
            pruned_by_lb_++;

            if (verbosity_ >= 2) {
                log_indent(depth);
                log_ << "[PRUNE-LB] cur_size=" << current_solution.size()
                     << " + lb=" << lb << " >= best_size=" << best_size_ << "\n";
            }
            
            return;
        }

        // this chooses the "most constrained" undominated vertex u
        // - "most constrained" means that its closed neighborhood has the fewest currently undominated vertices
        // rationale for this approach:
        // - branching on a vertex with few options typically reduces branching factor
        // - uncovers infeasible or unpromising subtrees sooner (so pruning or LB can cut them).
        // - useful for proving optimality faster
        int u = -1;
        int min_undom = INT_MAX;
        for (int v = 0; v < static_cast<int>(n_); ++v) {
            if (dominated_[v]) {
                continue;
            }
            int undom_neighbors = 0;
            for (int nb : closed_neighborhoods_[v]) {
                if (! dominated_[nb]) {
                    undom_neighbors++;
                }
            }
            if (undom_neighbors < min_undom) {
                min_undom = undom_neighbors;
                u = v;
            }
        }
        if (u < 0) {
            return;
        }

        // this constructs candidate choices for dominating chosen vertex u
        // each pair (new_coverage, vertex) represents the following:
        // - new_coverage: the number of newly dominated vertices that picking this vertex would produce
        // - vertex: the vertex to be picked to dominate u
        std::vector<std::pair<int, int>> candidates;
        candidates.emplace_back(0, u);
        for (int nb : closed_neighborhoods_[u]) {
            if (nb != u) {
                candidates.emplace_back(0, nb);
            }
        }
        // this computes the values of new_cover for each pair
        for (auto &p : candidates) {
            int v = p.second;
            int new_coverage = 0;
            for (int w : closed_neighborhoods_[v]) {
                if (! dominated_[w]) {
                    new_coverage++;
                }
            }
            p.first = new_coverage;
        }

        // sort descending by new_coverage, tie-break by vertex index
        std::sort(
            candidates.begin(), candidates.end(),
            [](const auto &a, const auto &b) {
                return a.first != b.first ? a.first > b.first : a.second < b.second;
            }
        );

        // branching itself
        for (auto [cover, v] : candidates) {
            // skip fully dominated vertices
            if (cover <= 0) {
                continue;
            }

            std::vector<int> newly_dominated;
            newly_dominated.reserve(cover);

            // adding our new vertex v to the candidate solution for the subtree to be scanned
            // recursively and remembering the newly dominated vertices
            for (int w : closed_neighborhoods_[v]) {
                if (! dominated_[w]) {
                    dominated_[w] = 1;
                    newly_dominated.emplace_back(w);
                }
            }
            current_solution.emplace_back(v);

            dfs(current_solution, dominated_count + static_cast<int>(newly_dominated.size()));

            // undo: removing vertex v and setting the newly dominated vertices back to undominated
            current_solution.pop_back();
            for (int w : newly_dominated) {
                dominated_[w] = 0;
            }

            // early stopping if current size + 1 >= best_size_
            if (current_solution.size() + 1 >= best_size_) {
                break;
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " graphfile [-v] [-vv]\n";
        return 1;
    }

    std::string filename = argv[1];
    int verbosity = 0;
    bool pure = false;
    for (int i = 2; i < argc; ++i) {
        std::string s = argv[i];
        if (s == "-v") verbosity = std::max(verbosity, 1);
        if (s == "-vv") verbosity = std::max(verbosity, 2);
        if (s == "--pure") pure = true;
    }

    try {
        auto g = Graph::loadFromFile(filename);
        std::cout << "Loaded graph: n = " << g->numVertices() << ", m = " << g->numEdges() << '\n';

        if (verbosity >= 1) {
            std::cerr << "[MAIN] verbosity=" << verbosity << "\n";
        }

        DominatingSetSolver solver(g, pure, verbosity, std::cerr);
        auto sol = solver.solve();

        std::cout << "Minimum dominating set size = " << sol.size() << '\n';
        std::cout << "Vertices (1-based):";
        
        for (int v : sol) std::cout << ' ' << (v + 1);
        
        std::cout << '\n';
    } catch (const std::exception& ex) {
        std::cerr << "Error: " << ex.what() << '\n';
        return 2;
    }

    return 0;
}
