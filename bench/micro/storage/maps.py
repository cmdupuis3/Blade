# writes the size variants of maps.blade and maps.f90: two stored maps and a fold, called again and again
for n, reps in ((203, 1500000), (1003, 400000), (5003, 80000), (20011, 20000), (700001, 300)):
    open(f"maps_{n}.blade", "w").write(f"""type I = Idx<{n}>
type A = Array<Float64 like I>
function round_(x: A, k: Int64) -> Float64 = {{
    let y: A = method_for(x) <@> lambda(u) -> 1.5 * u + Float64(k) |> compute
    let z: A = method_for(zip(x, y)) <@> lambda(u, v) -> u - 0.25 * v |> compute
    z(((k * 7) % {n} : I)) + y(((k * 3) % {n} : I))
}}
function all_() -> Float64 = {{
    let x: A = method_for(range<I>) <@> lambda(i) -> Float64(i) * 0.001 |> compute
    reduce(method_for(range<Idx<{reps}>>) <@> lambda(k) -> round_(x, Int64(k)), (+))
}}
let s = all_()
""")
    open(f"maps_{n}.f90", "w").write(f"""module m
  integer, parameter :: dp = kind(1d0), n = {n}
contains
  function round_(x, k) result(r)
    real(dp), intent(in) :: x(n)
    integer, intent(in) :: k
    real(dp) :: r
    real(dp), allocatable :: y(:), z(:)
    integer :: i
    allocate(y(n), z(n))
    do i = 1, n
      y(i) = 1.5_dp * x(i) + real(k, dp)
    end do
    call keep(y)
    do i = 1, n
      z(i) = x(i) - 0.25_dp * y(i)
    end do
    call keep(z)
    r = z(mod(k * 7, n) + 1) + y(mod(k * 3, n) + 1)
  end function
  subroutine keep(a)
    !GCC$ ATTRIBUTES noinline :: keep
    !DEC$ ATTRIBUTES NOINLINE :: keep
    real(dp), intent(inout) :: a(n)
    if (a(1) == huge(1._dp)) a(2) = 0
  end subroutine
end module
program p
  use m
  real(dp), allocatable :: x(:)
  real(dp) :: s
  integer :: i
  integer(8) :: t0, t1, rate
  call system_clock(t0, rate)
  allocate(x(n))
  do i = 1, n
    x(i) = (i - 1) * 0.001_dp
  end do
  s = 0
  do i = 0, {reps - 1}
    s = s + round_(x, i)
  end do
  call system_clock(t1)
  print '(a,f12.9,a)', 'maps completed in ', real(t1 - t0, dp) / rate, 's'
  print *, 's = ', s
end program
""")

    # what an expert writes: the caller keeps the two buffers
    kept = open(f"maps_{n}.f90").read()
    kept = kept.replace("function round_(x, k) result(r)", "function round_(x, k, y, z) result(r)")
    kept = kept.replace("    real(dp), allocatable :: y(:), z(:)\n", "    real(dp), intent(inout) :: y(n), z(n)\n")
    kept = kept.replace("    allocate(y(n), z(n))\n", "")
    kept = kept.replace("real(dp), allocatable :: x(:)", "real(dp), allocatable :: x(:), y(:), z(:)")
    kept = kept.replace("  allocate(x(n))", "  allocate(x(n), y(n), z(n))").replace("round_(x, i)", "round_(x, i, y, z)")
    open(f"maps_{n}_kept.f90", "w").write(kept)
