/* slean: Lean v4.38.0-rc2's generated `version.h` (from `src/version.h.in`). */
#pragma once
#define LEAN_VERSION_MAJOR 4
#define LEAN_VERSION_MINOR 38
#define LEAN_VERSION_PATCH 0
#define LEAN_VERSION_IS_RELEASE 1

// Additional version description like "nightly-2018-03-11"
#define LEAN_SPECIAL_VERSION_DESC "rc2"

#define LEAN_VERSION_STRING "4.38.0-rc2"

#if defined(__x86_64__) && defined(__linux__)
#define LEAN_PLATFORM_TARGET "x86_64-unknown-linux-gnu"
#elif defined(__aarch64__) && defined(__linux__)
#define LEAN_PLATFORM_TARGET "aarch64-unknown-linux-gnu"
#elif defined(__aarch64__) && defined(__APPLE__)
#define LEAN_PLATFORM_TARGET "arm64-apple-darwin"
#elif defined(__x86_64__) && defined(__APPLE__)
#define LEAN_PLATFORM_TARGET "x86_64-apple-darwin"
#elif defined(_WIN32) && defined(__x86_64__)
#define LEAN_PLATFORM_TARGET "x86_64-w64-windows-gnu"
#else
#error "slean: unsupported platform"
#endif

#define LEAN_MANUAL_ROOT "https://lean-lang.org/doc/reference/4.38.0-rc2/"
