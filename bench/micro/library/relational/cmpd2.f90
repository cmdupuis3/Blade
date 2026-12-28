program p
 use iso_fortran_env; implicit none
 integer(int64), parameter :: a=2003,b=2999
 real(real64), allocatable :: g(:,:), c(:), e(:); logical, allocatable :: m(:,:); integer(int64) :: i,j,c0,c1,cr,n,k; real(real64) :: s
 allocate(g(0:b-1,0:a-1))
 do i=0,a-1; do j=0,b-1; g(j,i)=real(mod(i*7919+j*104729+13,10007_int64),real64)/10007d0; end do; end do
 call system_clock(c0,cr)
 allocate(m(0:b-1,0:a-1)); m = g > 0.3d0
 c = pack(g,m); n=size(c); allocate(e(n)); s=0
 !$omp simd reduction(+:s)
 do k=1,n; e(k)=c(k)*c(k)+1d0; s=s+e(k); end do
 call system_clock(c1); print '(a,f12.6)','KERNEL ',real(c1-c0,real64)/cr; print '(a,es25.17e3)','chk = ',s; print '(a,i0)','cnt = ',n
 if (e(n)>1d9) print *,e(1)
end program
