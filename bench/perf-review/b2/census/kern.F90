! Fortran twins of kern.c. Suffix _i: the intrinsic instead of the hand loop.
module k
use iso_c_binding
implicit none
integer, parameter :: dp=c_double, n=NN, r=RR, c=CC
contains
function k_sum(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)
 end do
end function
function k_sum_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=sum(x)
end function
function k_prod(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=1
 !$omp simd reduction(*:s)
 do i=1,n
 s=s*x(i)
 end do
end function
function k_prod_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=product(x)
end function
function k_max(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=x(1)
 !$omp simd reduction(max:s)
 do i=1,n
 s=max(s,x(i))
 end do
end function
function k_max_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=maxval(x)
end function
function k_maxabs(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(max:s)
 do i=1,n
 s=max(s,abs(x(i)))
 end do
end function
function k_maxabs_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=maxval(abs(x))
end function
function k_argmax_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=maxloc(x,1)-1
end function
function k_argmin_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=minloc(x,1)-1
end function
function k_argmax(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 real(dp) :: m
 m=x(1)
!$omp simd reduction(max:m)
 do i=1,n
 m=max(m,x(i))
 end do
 s=0
 do i=1,n
 if (x(i)==m) then
 s=i-1
 exit
 end if
 end do
end function
function k_mean(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)
 end do
 s=s/n
end function
function k_variance(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 real(dp) :: m
 m=0
 !$omp simd reduction(+:m)
 do i=1,n
 m=m+x(i)
 end do
 m=m/n; s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+(x(i)-m)**2
 end do
 s=s/n
end function
function k_norm2(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)*x(i)
 end do
 s=sqrt(s)
end function
function k_norm2_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=norm2(x)
end function
function k_norm1(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+abs(x(i))
 end do
end function
function k_poly(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)*x(i)*x(i)+2*x(i)
 end do
end function
function k_count(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 if (x(i)>0.5_dp) s=s+1
 end do
end function
function k_count_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=count(x>0.5_dp,kind=c_int64_t)
end function
function k_masksum(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 if (x(i)>0.5_dp) s=s+x(i)
 end do
end function
function k_masksum_i(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=sum(x,mask=x>0.5_dp)
end function
function k_any(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=merge(1,0,any(x>2))
end function
function k_all(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=merge(1,0,all(x<2))
end function
subroutine k_two(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(*)
 integer :: i
 real(dp) :: s,q
 s=0;q=0
 !$omp simd reduction(+:s,q)
 do i=1,n
 s=s+x(i); q=q+x(i)*x(i)
 end do
 o(1)=s;o(2)=q
end subroutine
subroutine k_sibling(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(*)
 integer :: i
 real(dp) :: s,q
 s=0;q=0
 !$omp simd reduction(+:s,q)
 do i=1,n
 s=s+x(i); q=q+x(i)*x(i)
 end do
 o(1)=s;o(2)=q
end subroutine
subroutine k_four(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(*)
 integer :: i
 real(dp) :: a,b,d,e,t
 a=0;b=0;d=0;e=0
 !$omp simd reduction(+:a,b,d,e)
 do i=1,n
 t=x(i); a=a+t; b=b+t*t; d=d+t*t*t; e=e+(t*t)*(t*t)
 end do
 o(1)=a;o(2)=b;o(3)=d;o(4)=e
end subroutine
subroutine k_summary(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(*)
 integer :: i
 real(dp) :: s,lo,hi
 s=0;lo=x(1);hi=x(1)
!$omp simd reduction(+:s) reduction(min:lo) reduction(max:hi)
 do i=1,n
 s=s+x(i); lo=min(lo,x(i)); hi=max(hi,x(i))
 end do
 o(1)=s;o(2)=lo;o(3)=hi
end subroutine
subroutine k_cumsum(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(n)
 integer :: i
 real(dp) :: s
 s=0
 do i=1,n
 s=s+x(i); o(i)=s
 end do
end subroutine
subroutine k_cumrec(x,o) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp), intent(out) :: o(n)
 integer :: i
 real(dp) :: s
 s=0
 do i=1,n
 s=s+x(i); o(i)=s
 end do
end subroutine
function k_emalast(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 do i=1,n
 s=0.9_dp*s+0.1_dp*x(i)
 end do
end function
function k_dot(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)*y(i)
 end do
end function
function k_dot_i(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=dot_product(x,y)
end function
function k_sqdist(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+(x(i)-y(i))**2
 end do
end function
function k_maxdiff(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(max:s)
 do i=1,n
 s=max(s,abs(x(i)-y(i)))
 end do
end function
function k_maxdiff_i(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=maxval(abs(x-y))
end function
function k_covar(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 real(dp) :: a,b
 a=0;b=0
 !$omp simd reduction(+:a,b)
 do i=1,n
 a=a+x(i);b=b+y(i)
 end do
 a=a/n;b=b/n;s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+(x(i)-a)*(y(i)-b)
 end do
 s=s/n
end function
function k_wmean(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 real(dp) :: a,b
 a=0;b=0
 !$omp simd reduction(+:a,b)
 do i=1,n
 a=a+x(i)*y(i);b=b+y(i)
 end do
 s=a/b
end function
function k_sumf32(x) result(s) bind(c)
 real(c_float), intent(in) :: x(n)
 real(c_float) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)
 end do
end function
function k_dotf32(x) result(s) bind(c)
 real(c_float), intent(in) :: x(n)
 real(c_float) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)*x(i)
 end do
end function
function k_maxf32(x) result(s) bind(c)
 real(c_float), intent(in) :: x(n)
 real(c_float) :: s
 integer :: i
 s=x(1)
 !$omp simd reduction(max:s)
 do i=1,n
 s=max(s,x(i))
 end do
end function
function k_maxf32_i(x) result(s) bind(c)
 real(c_float), intent(in) :: x(n)
 real(c_float) :: s
 integer :: i
 s=maxval(x)
end function
function k_sumf32w(x) result(s) bind(c)
 real(c_float), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+real(x(i),dp)
 end do
end function
function k_sumi32(x) result(s) bind(c)
 integer(c_int32_t), intent(in) :: x(n)
 integer(c_int32_t) :: s
 integer :: i
 s=sum(x)
end function
function k_sumi32w(x) result(s) bind(c)
 integer(c_int32_t), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)
 end do
end function
function k_sumi64(x) result(s) bind(c)
 integer(c_int64_t), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=sum(x)
end function
function k_maxi32(x) result(s) bind(c)
 integer(c_int32_t), intent(in) :: x(n)
 integer(c_int32_t) :: s
 integer :: i
 s=maxval(x)
end function
function k_argmaxi32(x) result(s) bind(c)
 integer(c_int32_t), intent(in) :: x(n)
 integer(c_int64_t) :: s
 integer :: i
 s=maxloc(x,1)-1
end function
subroutine k_sumc128(x,o) bind(c)
 complex(dp), intent(in) :: x(n)
 complex(dp), intent(out) :: o
 integer :: i
 complex(dp) :: s
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+x(i)
 end do
 o=s
end subroutine
subroutine k_norm2c128(x,o) bind(c)
 complex(dp), intent(in) :: x(n)
 complex(dp), intent(out) :: o
 integer :: i
 real(dp) :: s
 s=0
 !$omp simd reduction(+:s)
 do i=1,n
 s=s+real(x(i),dp)**2+aimag(x(i))**2
 end do
 o=s
end subroutine
function k_rsum(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 s=0
 do i=1,n
 s=s+x(i)
 end do
end function
function k_rdot(x,y) result(s) bind(c)
 real(dp), intent(in) :: x(n), y(n)
 real(dp) :: s
 integer :: i
 s=0
 do i=1,n
 s=s+x(i)*y(i)
 end do
end function
function k_rvariance(x) result(s) bind(c)
 real(dp), intent(in) :: x(n)
 real(dp) :: s
 integer :: i
 real(dp) :: m
 m=0
 do i=1,n
 m=m+x(i)
 end do
 m=m/n; s=0
 do i=1,n
 s=s+(x(i)-m)**2
 end do
 s=s/n
end function
subroutine k_rowsum(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+a(i,j)
 end do
 o(j)=s
 end do
end subroutine
subroutine k_rowmean(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+a(i,j)
 end do
 o(j)=s/c
 end do
end subroutine
subroutine k_rowsum_i(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 o=sum(a,1)
end subroutine
subroutine k_rrowsum(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 o=sum(a,1)
end subroutine
subroutine k_rowmax(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=a(1,j)
!$omp simd reduction(max:s)
 do i=1,c
 s=max(s,a(i,j))
 end do
 o(j)=s
 end do
end subroutine
subroutine k_rowmax_i(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 o=maxval(a,1)
end subroutine
subroutine k_rownorm(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+a(i,j)**2
 end do
 o(j)=sqrt(s)
 end do
end subroutine
subroutine k_rowvar(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s,q
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+a(i,j)
 end do
 s=s/c;q=0
!$omp simd reduction(+:q)
 do i=1,c
 q=q+(a(i,j)-s)**2
 end do
 o(j)=q/c
 end do
end subroutine
subroutine k_rowargmax(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 integer(c_int64_t), intent(out) :: o(r)
 integer :: i,j
 o=maxloc(a,1)-1
end subroutine
subroutine k_matvec(a,u,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(r)
 real(dp), intent(in) :: u(c)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+a(i,j)*u(i)
 end do
 o(j)=s
 end do
end subroutine
subroutine k_colsum(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(c)
 integer :: i,j
 o=0
 do j=1,r
 o=o+a(:,j)
 end do
end subroutine
subroutine k_colsum2(a,o) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(out) :: o(c)
 integer :: i,j
 o=sum(a,2)
end subroutine
function k_allsum(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i,j
 s=0
!$omp simd reduction(+:s) collapse(2)
 do j=1,r
 do i=1,c
 s=s+a(i,j)
 end do
 end do
end function
function k_allsum_i(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i
 s=sum(a)
end function
function k_allsum2(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i,j
 s=0
!$omp simd reduction(+:s) collapse(2)
 do j=1,r
 do i=1,c
 s=s+a(i,j)
 end do
 end do
end function
function k_allmax(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i,j
 s=a(1,1)
!$omp simd reduction(max:s) collapse(2)
 do j=1,r
 do i=1,c
 s=max(s,a(i,j))
 end do
 end do
end function
function k_frob(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i,j
 s=0
!$omp simd reduction(+:s) collapse(2)
 do j=1,r
 do i=1,c
 s=s+a(i,j)**2
 end do
 end do
end function
function k_frobop(a) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp) :: s
 integer :: i,j
 s=0
!$omp simd reduction(+:s) collapse(2)
 do j=1,r
 do i=1,c
 s=s+a(i,j)**2
 end do
 end do
end function
function k_frobdiff(a,b) result(s) bind(c)
 real(dp), intent(in) :: a(c,r),b(c,r)
 real(dp) :: s
 integer :: i,j
 s=0
!$omp simd reduction(+:s) collapse(2)
 do j=1,r
 do i=1,c
 s=s+(a(i,j)-b(i,j))**2
 end do
 end do
end function
function k_quad(a,v,u) result(s) bind(c)
 real(dp), intent(in) :: a(c,r)
 real(dp), intent(in) :: v(r),u(c)
 real(dp) :: s
 integer :: i,j
 real(dp) :: q
 s=0
 do j=1,r
 q=0
!$omp simd reduction(+:q)
 do i=1,c
 q=q+a(i,j)*u(i)
 end do
 s=s+v(j)*q
 end do
end function
function k_outerall(v,u) result(s) bind(c)
 real(dp), intent(in) :: v(r),u(c)
 real(dp) :: s
 integer :: i,j
 real(dp) :: q
 s=0
 do j=1,r
 q=0
!$omp simd reduction(+:q)
 do i=1,c
 q=q+(v(j)-u(i))**2
 end do
 s=s+q
 end do
end function
subroutine k_outerrow(v,u,o) bind(c)
 real(dp), intent(in) :: v(r),u(c)
 real(dp), intent(out) :: o(r)
 integer :: i,j
 real(dp) :: s
 do j=1,r
 s=0
!$omp simd reduction(+:s)
 do i=1,c
 s=s+(v(j)-u(i))**2
 end do
 o(j)=s
 end do
end subroutine
end module
