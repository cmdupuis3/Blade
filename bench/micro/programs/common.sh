# compilers and flags for the C and Fortran side
TC=/home/user/perf/tc
CF="${XCF:-} -O3 -march=native -fopenmp-simd"
gcc16()  { "$TC/gnu/bin/gcc" $CF "$1" -o "$2" -lm -Wl,-rpath,$TC/gnu/lib; }
clang18(){ clang-18 $CF "$1" -o "$2" -lm 2>/dev/null || clang $CF "$1" -o "$2" -lm; }
gfort()  { "$TC/fbin/gfortran" -O3 -march=native -fopenmp-simd "$1" -o "$2" -Wl,-rpath,$TC/gnu/lib; }
ifx26()  { "$TC/fbin/ifx" -O3 -xHost -qopenmp-simd -fp-model=precise "$1" -o "$2" -Wl,-rpath,$TC/intel/lib; }
