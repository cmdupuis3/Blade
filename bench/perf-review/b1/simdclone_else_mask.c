double myexp(double) __asm__("exp") __attribute__((const,nothrow,simd));
void f(const double*restrict x,const double*restrict y,double*restrict o,int n){for(int i=0;i<n;i++) o[i]= x[i]==2.0? x[i]*x[i] : myexp(x[i]);}
void g(const double*restrict x,const double*restrict y,double*restrict o,int n){for(int i=0;i<n;i++) o[i]= x[i]==2.0? myexp(x[i]):x[i]*x[i];}
