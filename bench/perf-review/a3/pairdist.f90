! pairdist / expert: the expert of bench/kernels/pairkernel with K = 1 / sqrt(r2 + 0.01), the diagonal stored as 1 / sqrt(0.01).
include 'bench_support.f90'

program pairdist_expert
  use, intrinsic :: iso_fortran_env, only: int64, real64
  use bench_support
  implicit none
  integer, parameter :: n = 2503   ! SIZE n
  integer, parameter :: seed_x = 10000019, seed_y = 20000038, seed_z = 30000057
  real(real64), parameter :: lo = 0.0_real64, hi = 1.0_real64
  integer(int64), parameter :: ncell = int(n, int64) * int(n + 1, int64) / 2
  real(real64), allocatable :: x(:), y(:), z(:), kp(:)
  real(real64) :: cs, ics, dx, dy, dz, w, xj, yj, zj
  integer :: i, j
  integer(int64) :: jo

  call bench_start()
  allocate(x(n), y(n), z(n), kp(ncell))
  do i = 1, n
    x(i) = lcg(i - 1, seed_x, lo, hi)
    y(i) = lcg(i - 1, seed_y, lo, hi)
    z(i) = lcg(i - 1, seed_z, lo, hi)
  end do

  cs = 0.0_real64
#ifndef BENCH_INPUTONLY
  !$omp parallel do schedule(dynamic) private(jo, xj, yj, zj, i, dx, dy, dz, w) reduction(+:cs)
  do j = n, 1, -1
    jo = int(j, int64) * int(j - 1, int64) / 2
    xj = x(j)
    yj = y(j)
    zj = z(j)
    do i = 1, j - 1
      dx = x(i) - xj
      dy = y(i) - yj
      dz = z(i) - zj
      kp(jo + i) = 1.0_real64 / sqrt(dx * dx + dy * dy + dz * dz + 0.01_real64)
    end do
    kp(jo + j) = 1.0_real64 / sqrt(0.01_real64)
    w = 0.0_real64
#ifdef BENCH_LICENSED
    !$omp simd reduction(+:w)
#endif
    do i = 1, j - 1
      w = w + kp(jo + i) * kp(jo + i)
    end do
    cs = cs + (2.0_real64 * w + kp(jo + j) * kp(jo + j))
  end do
  !$omp end parallel do
#endif

  ! input checksum in the order of the Blade source: per point (x + y + z), then the sum
  ics = 0.0_real64
  do i = 1, n
    ics = ics + (x(i) + y(i) + z(i))
  end do
  call bench_stop_and_report('pairdist')
  call bench_print('checksum', cs)
  call bench_print('input_checksum', ics)
#if defined(BENCH_DUMP) && !defined(BENCH_INPUTONLY)
  ! K row-major over the full logical matrix, read through the packed upper triangle
  call bench_dump_open('pairdist')
  do i = 1, n
    do j = 1, n
      jo = int(max(i, j), int64) * int(max(i, j) - 1, int64) / 2 + min(i, j)
      call bench_dump(kp(jo))
    end do
  end do
  call bench_dump_close()
#endif
  deallocate(x, y, z, kp)
end program pairdist_expert
