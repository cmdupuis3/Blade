program p
 use iso_fortran_env; implicit none
 integer(int64), parameter :: n=20001,w=101
 real(real64), allocatable :: x(:), b(:); integer(int64) :: i,j,q,c0,c1,cr,lo,hi; real(real64) :: s,t
 allocate(x(0:n-1), b(0:n*(2*w+1)-w*(w+1)-1))
 do i=0,n-1; x(i)=real(mod(i*7919+13,10007_int64),real64)/10007d0; end do
 q=0
 do i=0,n-1; do j=max(0_int64,i-w),min(n-1,i+w); b(q)=x(i)*x(j)+0.5d0; q=q+1; end do; end do
 call system_clock(c0,cr); q=0; s=0
 do i=0,n-1
  lo=max(0_int64,i-w); hi=min(n-1,i+w); t=0
  !$omp simd reduction(+:t)
  do j=0,hi-lo; t=t+b(q+j)*x(lo+j); end do
  s=s+t*x(i); q=q+hi-lo+1
 end do
 call system_clock(c1); print '(a,f12.6)','KERNEL ',real(c1-c0,real64)/cr; print '(a,es25.17e3)','total = ',s
end program
