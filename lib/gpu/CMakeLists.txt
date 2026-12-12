# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The device backend (gpu_backend.h, docs/gpu-prover.md). GORDIEHOWE_MLX=ON
# builds the MLX implementation for the Apple-silicon GPU; OFF, the default,
# builds a stub that reports no device, and the provers run their CPU
# routines only. Every executable links the backend through util.
#
# MLX comes from a Python package (pip install mlx), which ships the C++
# headers, libmlx.dylib and the Metal library beside it. GORDIEHOWE_MLX_ROOT
# names the package directory; unset, it is asked of GORDIEHOWE_MLX_PYTHON
# (python -m mlx --cmake-dir). The package's CMake targets name framework
# paths inside Xcode.app, which a Command Line Tools installation does not
# have, so the library is linked by path instead: libmlx.dylib itself
# records the frameworks it loads.
if(GORDIEHOWE_MLX)
  set(GORDIEHOWE_MLX_PYTHON "python3" CACHE STRING
      "A Python interpreter whose environment has the mlx package")
  set(GORDIEHOWE_MLX_ROOT "" CACHE PATH
      "The mlx package directory (holding include/ and lib/)")
  if(NOT GORDIEHOWE_MLX_ROOT)
    execute_process(COMMAND ${GORDIEHOWE_MLX_PYTHON} -m mlx --cmake-dir
                    OUTPUT_VARIABLE gh_mlx_root
                    OUTPUT_STRIP_TRAILING_WHITESPACE
                    RESULT_VARIABLE gh_mlx_result)
    if(NOT gh_mlx_result EQUAL 0 OR NOT IS_DIRECTORY "${gh_mlx_root}")
      message(FATAL_ERROR "GORDIEHOWE_MLX=ON: ${GORDIEHOWE_MLX_PYTHON} has no "
        "mlx package. Install it (pip install mlx) and set "
        "GORDIEHOWE_MLX_PYTHON, or set GORDIEHOWE_MLX_ROOT.")
    endif()
    set(GORDIEHOWE_MLX_ROOT "${gh_mlx_root}" CACHE PATH
        "The mlx package directory (holding include/ and lib/)" FORCE)
  endif()
  find_library(GORDIEHOWE_MLX_LIBRARY mlx
               HINTS "${GORDIEHOWE_MLX_ROOT}/lib" NO_DEFAULT_PATH REQUIRED)
  message(STATUS "MLX device backend: ${GORDIEHOWE_MLX_LIBRARY}")
  # A CUDA build of MLX (Linux) takes the kernels as CUDA C++; the Metal
  # build, on Apple silicon, as Metal Shading Language.
  if(APPLE)
    set(gh_mlx_cuda_default OFF)
  else()
    set(gh_mlx_cuda_default ON)
  endif()
  option(GORDIEHOWE_MLX_CUDA "The MLX package is a CUDA build"
         ${gh_mlx_cuda_default})
  add_library(gpu_backend STATIC gpu_backend_mlx.cc)
  if(GORDIEHOWE_MLX_CUDA)
    target_compile_definitions(gpu_backend PRIVATE GORDIEHOWE_MLX_CUDA=1)
  endif()
  target_include_directories(gpu_backend SYSTEM PRIVATE
                             "${GORDIEHOWE_MLX_ROOT}/include")
  # MLX's allocator class has members under #ifndef NDEBUG; the package is a
  # release build, so this file always sees the release layout.
  target_compile_definitions(gpu_backend PRIVATE NDEBUG)
  target_link_libraries(gpu_backend PRIVATE ${GORDIEHOWE_MLX_LIBRARY}
                        OpenSSL::Crypto)
else()
  add_library(gpu_backend STATIC gpu_backend_stub.cc)
endif()

proofs_add_tests(gpu_backend_test)
target_link_libraries(gpu_backend_test OpenSSL::Crypto)

# The kernels as host C++ (kernel_emit.cc), and the backend's pipelines
# over them (kernel_host_test.cc): the kernels' logic in every build, device
# or not. The emitter runs on the build host, so a cross build has no host
# test.
add_executable(gpu_kernel_emit kernel_emit.cc)
if(NOT CMAKE_CROSSCOMPILING)
  add_custom_command(
    OUTPUT ${CMAKE_CURRENT_BINARY_DIR}/host_kernels.inc
    COMMAND gpu_kernel_emit host > ${CMAKE_CURRENT_BINARY_DIR}/host_kernels.inc
    DEPENDS gpu_kernel_emit
    VERBATIM)
  proofs_add_test(kernel_host_test
                  ${CMAKE_CURRENT_BINARY_DIR}/host_kernels.inc)
  target_include_directories(kernel_host_test PRIVATE
                             ${CMAKE_CURRENT_BINARY_DIR})
  target_link_libraries(kernel_host_test OpenSSL::Crypto)
endif()

# Kernel microbenchmarks against the CPU routines (build/bench/).
add_executable(gpu_kernel_bench gpu_kernel_bench.cc)
target_link_libraries(gpu_kernel_bench util OpenSSL::Crypto)
set_target_properties(gpu_kernel_bench PROPERTIES RUNTIME_OUTPUT_DIRECTORY
                      ${CMAKE_BINARY_DIR}/bench)
