cmake_minimum_required(VERSION 3.15)
project(bnb_domset LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_executable(bnb_domset main.cpp)

if(MSVC)
  target_compile_options(bnb_domset PRIVATE /W4 /permissive-)
else()
  target_compile_options(bnb_domset PRIVATE -Wall -Wextra -Wpedantic -Wconversion)
endif()
