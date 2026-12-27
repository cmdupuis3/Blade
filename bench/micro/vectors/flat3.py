import re,sys
n=sys.argv[1]; s=open(f'k/{n}.cpp').read()
P='''
template<class T,int N> struct FP { T* b; const size_t* e; auto operator[](size_t i) const { if constexpr (N==1) return b[i]; else if constexpr (N==2) return b+i*e[1]; else { size_t s=1; for(int d=1;d<N;d++) s*=e[d]; return FP<T,N-1>{b+i*s,e+1}; } } };
template<int N> struct Flat { FP<double,N> data; const size_t* extents; auto operator[](size_t i) const { return data[i]; } };
template<int N> static inline FP<double,N> flat_alloc(const size_t* e) { size_t c=1; for(int d=0;d<N;d++) c*=e[d]; return { blade_pool::alloc<double>(c), e }; }
template<int N> static inline void flat_free(FP<double,N> d, const size_t* e) { size_t c=1; for(int q=0;q<N;q++) c*=e[q]; blade_pool::release(d.b, c); }
namespace nested_array_utilities { template<int N> static inline double* pool_base(FP<double,N> d) { return d.b; } }
'''
for r in '23':
    s=s.replace(f'deallocate<typename promote<double, {r}>::type, nullptr>(',f'flat_free<{r}>(').replace(f'allocate<typename promote<double, {r}>::type, nullptr>(',f'flat_alloc<{r}>(').replace(f'Array<double, {r}>',f'Flat<{r}>')
i=s.index('// Run record (BLADE_RUN_RECORD)')
open(f'k/c1_flat_{n}.cpp','w').write(s[:i]+P+s[i:])
