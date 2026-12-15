# Stand-Alone UDP Executables
# Just for testing.

if (NOT UNIX)
  return()
endif ()

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)
add_compile_definitions(_POSIX_C_SOURCE=200112L)

add_executable(udp_ThreeColorRing act.h protocol.c protocol.h)
if (NOT APPLE)
  target_link_libraries(udp_ThreeColorRing rt)
endif ()
