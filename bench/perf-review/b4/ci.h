#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <chrono>
#include <vector>
#include <algorithm>
static inline double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
/* x_i = ((i*k + s) % m) / m : exact in both languages */
static inline double gv(int64_t i,int64_t k,int64_t s,int64_t m){return (double)((i*k+s)%m)/(double)m;}
static double T0;
static inline double* dal(size_t n){return (double*)malloc(n*sizeof(double));}
static inline void start(){T0=now();}
static inline void stop(){double t=now();printf("KERNEL %.6f\n",t-T0);}
#define R __restrict
static inline void keep(void*p){__asm__ volatile(""::"g"(p):"memory");}
