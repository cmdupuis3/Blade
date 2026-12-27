program p
 integer,parameter::dp=kind(1d0),n=1500007
 complex(dp),allocatable::a(:),b(:),c(:)
 complex(dp)::s1,s2; integer::i; integer(8)::t0,t1,r
 call system_clock(t0,r)
 allocate(a(n),b(n),c(n))
 do i=1,n; a(i)=cmplx((i-1)*0.001_dp,1._dp,dp); end do
 do i=1,n; b(i)=a(i)*a(i)+1._dp; end do
 do i=1,n; c(i)=a(i)*b(i); end do
 s1=0;s2=0
 !$omp simd reduction(+:s1)
 do i=1,n; s1=s1+c(i); end do
 !$omp simd reduction(+:s2)
 do i=1,n; s2=s2+b(i); end do
 call system_clock(t1); print '(a,f12.9,a)','cplx completed in ',real(t1-t0,dp)/r,'s'; print *,s1+s2
end program
