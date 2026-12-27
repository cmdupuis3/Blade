! Expert Fortran for l96.blade
module l96m
  implicit none
  integer, parameter :: n = 40, nt = 60001
  real(8), parameter :: dt = 0.05d0
contains
  subroutine tend(x, f, k)
    real(8), intent(in) :: x(-1:n+1), f
    real(8), intent(out) :: k(n)
    integer :: i
    do i = 1, n
      k(i) = (x(i+1) - x(i-2)) * x(i-1) - x(i) + f
    end do
  end subroutine
  subroutine wrap(g)
    real(8), intent(inout) :: g(-1:n+1)
    g(-1) = g(n-1); g(0) = g(n); g(n+1) = g(1)
  end subroutine
  subroutine step(x, f, y)
    real(8), intent(in) :: x(n), f
    real(8), intent(out) :: y(n)
    real(8) :: g(-1:n+1), k1(n), k2(n), k3(n), k4(n)
    g(1:n) = x; call wrap(g); call tend(g, f, k1)
    g(1:n) = x + 0.5d0*dt*k1; call wrap(g); call tend(g, f, k2)
    g(1:n) = x + 0.5d0*dt*k2; call wrap(g); call tend(g, f, k3)
    g(1:n) = x + dt*k3; call wrap(g); call tend(g, f, k4)
    y = x + (dt/6.0d0)*(k1 + 2.0d0*k2 + 2.0d0*k3 + k4)
  end subroutine
  real(8) function trap(q)
    real(8), intent(in) :: q(nt)
    integer :: t
    trap = 0
    !$omp simd reduction(+:trap)
    do t = 1, nt
      trap = trap + q(t)
    end do
    trap = dt*(trap - 0.5d0*(q(1)+q(nt)))
  end function
end module
program l96
  use l96m
  implicit none
  real(8), allocatable :: x(:,:), tot(:), en(:)
  real(8) :: f, s, e
  integer :: i, t
  integer(8) :: c0, c1, cr
  call system_clock(c0, cr)
  allocate(x(n,nt), tot(nt), en(nt))
  do i = 1, n
    x(i,1) = 8.0d0 + 0.01d0*dble(i-1)
  end do
  do t = 2, nt
    call step(x(:,t-1), 8.0d0, x(:,t))
  end do
  do t = 1, nt
    s = 0; e = 0
    !$omp simd reduction(+:s,e)
    do i = 1, n
      s = s + x(i,t); e = e + x(i,t)*x(i,t)
    end do
    tot(t) = s; en(t) = 0.5d0*e
  end do
  f = (2.0d0*trap(en) + en(nt) - en(1))/trap(tot)
  call system_clock(c1)
  print '(a,f12.7,a)', 'l96 completed in ', dble(c1-c0)/dble(cr), 's'
  print *, 'f_est = ', f, x(1,101), x(1,201)
end program
