program p
 use iso_fortran_env; implicit none
 integer(int64), parameter :: np=4003,ns=2003
 real(real64), allocatable :: a(:,:), x(:), y(:), t(:); integer(int64) :: i,j,c0,c1,cr
 allocate(a(0:ns-1,0:np-1),x(0:np-1))
 do i=0,np-1; x(i)=real(mod(i*3571+7,9973_int64),real64)/9973d0; do j=0,ns-1; a(j,i)=real(mod(i*7919+j*104729+13,10007_int64),real64)/10007d0; end do; end do
 call system_clock(c0,cr); allocate(t(0:ns-1),y(0:np-1)); t=matmul(a,x); y=matmul(t,a)
 call system_clock(c1); print '(a,f12.6)','KERNEL ',real(c1-c0,real64)/cr; print '(a,es25.17e3)','chk = ',y(0)+y(17)*2+y(4000)*3
end program
