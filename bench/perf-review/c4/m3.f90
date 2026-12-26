module k
 integer,parameter::dp=kind(1d0),n=NN
contains
 pure function prod(a,b) result(c)
  real(dp),intent(in)::a(n,n),b(n,n); real(dp)::c(n,n),s; integer::i,j,l
  do j=1,n; do i=1,n; s=0
   !$omp simd reduction(+:s)
   do l=1,n; s=s+a(l,j)*b(l,i); end do
   c(i,j)=s; end do; end do
 end function
 pure function step(p) result(o)
  real(dp),intent(in)::p(n,n); real(dp)::o(n,n),q(n,n),r(n,n),u(n,n),nn
  q=prod(p,p); r=prod(q,p); u=(q+r*0.25_dp)-p*0.5_dp; nn=1+sum(u*u); o=u/nn+0.1_dp
 end function
end module
program m
 use k; real(dp)::p(n,n),q(n,n); integer::i,j; integer(8)::t0,t1,r
 call system_clock(t0,r)
 do j=1,n;do i=1,n; p(i,j)=1._dp/(i+j-1); end do; end do
 do i=1,NS-1; q=step(p); p=q; end do
 call system_clock(t1); print '(a,f12.9,a)','m completed in ',real(t1-t0,dp)/r,'s'; print *,'s = ',sum(p)
end program
