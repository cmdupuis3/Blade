! Radial-velocity planet search with stellar activity modelled jointly: the Fortran twin of
! rvsearch.blade. Same algorithm, same random numbers, same outputs; README.md has the method
! and PROVENANCE.md the source of each step ([Pn]). Small matrices are written as explicit
! loops of constant length, the scan runs over lanes of frequencies.
program rvsearch
  use, intrinsic :: iso_fortran_env, only: int64, real64, output_unit
  implicit none
  integer, parameter :: dp = real64
  integer, parameter :: n = 200                      ! SIZE: rows of the data file
  integer, parameter :: n_blocks = 64, n_lanes = 64  ! SIZE: frequency blocks, lanes per block
  integer, parameter :: n_pop = 64, n_gen = 150, n_top = 6, n_par = 11
  real(dp), parameter :: two_pi = 6.283185307179586_dp, f_lo = 0.005_dp, df = 0.00001_dp
  integer, parameter :: prot = 1, qf = 2, fh = 3, vc = 4, vr = 5, lc = 6, bc = 7, br = 8, jrv = 9
  type :: star_model
    real(dp) :: h(4, 3), prior(4)
    real(dp) :: r(3, n), stp(4, 4, n)                ! stp(j, i, k) = A(i, j) over gap k
    real(dp) :: p(4, 4, n), si(3, 3, n), kal(3, 4, n)
  end type star_model

  real(dp) :: t(n), y(3, n), err2(3, n), bas(3, n, 4), sd(3), t_mean, span
  real(dp) :: theta(n_par), lnl, chi2
  real(dp) :: ky(3, n), kb(3, n, 4), g_inv(4, 4), beta(4), z_rv(n)
  real(dp) :: f_loop(4, 4, n), u_in(4, n), alpha2(4, n), delta(n)
  real(dp) :: cf(n_lanes, n), sf(n_lanes, n), found_at(n_lanes, n_blocks, 3)
  type(star_model), allocatable :: star
  integer(int64) :: tick0, tick1, tick2, rate
  integer :: b, k, at(2), peak
  real(dp) :: z_max, a, wt, tw, t_eff, band

  allocate (star)
  call system_clock(tick0, rate)
  call read_star()
  call fit(theta, lnl)
  call system_clock(tick1)
  call filter(theta, star)
  call nuisance()
  call absorb()
  do k = 1, n
    do b = 1, n_lanes
      a = two_pi * df * real(b - 1, dp) * (t(k) - t_mean)
      cf(b, k) = cos(a); sf(b, k) = sin(a)
    end do
  end do
  !$omp parallel do schedule(static)
  do b = 1, n_blocks
    call scan(b)
  end do
  !$omp end parallel do

  at = maxloc(found_at(:, :, 1))
  peak = (at(2) - 1) * n_lanes + at(1) - 1
  z_max = found_at(at(1), at(2), 1)
  wt = sum(delta); tw = dot_product(delta, t) / wt
  t_eff = sqrt(2 * two_pi * sum(delta * (t - tw)**2) / wt)     ! [P9]
  band = df * real(n_blocks * n_lanes, dp) * t_eff
  call system_clock(tick2)
  write (output_unit, '(a,f0.6,a,f0.6,a)') 'fit ', real(tick1 - tick0, dp) / rate, 's  search ', real(tick2 - tick1, dp) / rate, 's'
  write (output_unit, '(a,*(es24.16e3,:,","))') 'theta = ', theta
  write (output_unit, '(a,es24.16e3)') 'lnl = ', lnl
  write (output_unit, '(a,es24.16e3)') 'chi2 = ', chi2
  write (output_unit, '(a,es24.16e3)') 'z_sum = ', sum(found_at(:, :, 1))
  write (output_unit, '(a,es24.16e3)') 'z_max = ', z_max
  write (output_unit, '(a,i0)') 'peak = ', peak
  write (output_unit, '(a,es24.16e3)') 'period = ', 1 / (f_lo + df * real(peak, dp))
  write (output_unit, '(a,es24.16e3)') 'k_planet = ', hypot(found_at(at(1), at(2), 2), found_at(at(1), at(2), 3))
  write (output_unit, '(a,es24.16e3)') 'log10_fap = ', (log(1 + band * sqrt(z_max)) - z_max) / log(10.0_dp)

contains

  subroutine read_star()
    integer :: u, i, s
    real(dp) :: row(7)
    character(len=256) :: path
    path = 'data/star200.csv'
    if (command_argument_count() > 0) call get_command_argument(1, path)
    open (newunit=u, file=trim(path), status='old', action='read')
    read (u, *)
    do i = 1, n
      read (u, *) row
      t(i) = row(1); y(:, i) = row([2, 4, 6]); err2(:, i) = row([3, 5, 7])**2
    end do
    close (u)
    t_mean = sum(t) / n; span = t(n) - t(1)
    do s = 1, 3
      y(s, :) = y(s, :) - sum(y(s, :)) / n
      sd(s) = sqrt(sum(y(s, :)**2) / n)
    end do
    bas = 0
    bas(1, :, 1) = 1; bas(1, :, 2) = (t - t_mean) / span; bas(2, :, 3) = 1; bas(3, :, 4) = 1
  end subroutine read_star

  ! One pass of the Kalman filter: predicted variance, innovation precision, gain [P4].
  subroutine filter(th, m)
    real(dp), intent(in) :: th(n_par)
    type(star_model), intent(inout) :: m
    real(dp) :: ph(3, 4), s(3, 3), q(4, 4), ap(4, 4), c(6), d, root, w, e1, e2, c1, c2, s1, s2, h1, h2, dt
    integer :: k, i, j, l
    m%h(:, 1) = [th(vc), th(vr), th(vc), 2 * th(vr)]                    ! [P1]
    m%h(:, 2) = [th(lc), 0.0_dp, th(lc), 0.0_dp]
    m%h(:, 3) = [th(bc), th(br), th(bc), 2 * th(br)]
    m%prior = [1.0_dp, 1.0_dp, th(fh), th(fh)]
    root = sqrt(1 - 1 / (4 * th(qf)**2)); w = two_pi / th(prot)
    m%stp = 0
    do k = 1, n
      m%r(:, k) = err2(:, k) + th(jrv:jrv + 2)**2
      dt = 1.0e6_dp * span                                              ! the last epoch leads nowhere
      if (k < n) dt = t(k + 1) - t(k)
      e1 = exp(-w * dt / (2 * th(qf))); e2 = e1 * e1                     ! [P2, P3]
      c1 = e1 * cos(w * root * dt); c2 = e2 * cos(2 * w * root * dt)
      s1 = e1 * sin(w * root * dt) / root; s2 = e2 * sin(2 * w * root * dt) / root
      h1 = s1 / (2 * th(qf)); h2 = s2 / (2 * th(qf))
      m%stp(1:2, 1, k) = [c1 + h1, s1]; m%stp(1:2, 2, k) = [-s1, c1 - h1]
      m%stp(3:4, 3, k) = [c2 + h2, s2]; m%stp(3:4, 4, k) = [-s2, c2 - h2]
    end do
    m%p(:, :, 1) = 0
    do i = 1, 4
      m%p(i, i, 1) = m%prior(i)
    end do
    do k = 1, n
      do i = 1, 4
        do j = 1, 3
          ph(j, i) = sum(m%p(:, i, k) * m%h(:, j))
        end do
      end do
      do j = 1, 3
        do i = 1, 3
          s(i, j) = sum(m%h(:, i) * ph(j, :))
        end do
        s(j, j) = s(j, j) + m%r(j, k)
      end do
      c(1) = s(2, 2) * s(3, 3) - s(2, 3)**2;           c(2) = s(1, 3) * s(2, 3) - s(1, 2) * s(3, 3)
      c(3) = s(1, 2) * s(2, 3) - s(1, 3) * s(2, 2);    c(4) = s(1, 1) * s(3, 3) - s(1, 3)**2
      c(5) = s(1, 2) * s(1, 3) - s(1, 1) * s(2, 3);    c(6) = s(1, 1) * s(2, 2) - s(1, 2)**2
      d = 1 / (s(1, 1) * c(1) + s(1, 2) * c(2) + s(1, 3) * c(3))
      m%si(:, 1, k) = d * c(1:3); m%si(:, 2, k) = d * [c(2), c(4), c(5)]; m%si(:, 3, k) = d * [c(3), c(5), c(6)]
      do i = 1, 4
        do j = 1, 3
          m%kal(j, i, k) = sum(ph(:, i) * m%si(:, j, k))
        end do
      end do
      if (k == n) exit
      do j = 1, 4
        do i = 1, 4
          q(i, j) = m%p(i, j, k) - sum(m%kal(:, i, k) * ph(:, j))
        end do
        q(j, j) = q(j, j) - m%prior(j)
      end do
      do j = 1, 4
        do i = 1, 4
          ap(j, i) = sum(m%stp(:, i, k) * q(:, j))
        end do
      end do
      do j = 1, 4
        do i = 1, 4
          m%p(i, j, k + 1) = sum(ap(:, i) * m%stp(:, j, k))
        end do
        m%p(j, j, k + 1) = m%p(j, j, k + 1) + m%prior(j)
      end do
    end do
  end subroutine filter

  ! Log likelihood with the nuisance terms fitted out [P4, P5]; O(epochs).
  function loglik(th, m) result(l)
    real(dp), intent(in) :: th(n_par)
    type(star_model), intent(inout) :: m
    real(dp) :: l, x(4, 5), e(3, 5), sie(3, 5), post(4), g(5, 5), logdet
    integer :: k, i, c, a
    call filter(th, m)
    x = 0; g = 0; logdet = 0
    do k = 1, n
      do c = 1, 5
        do i = 1, 3
          if (c == 1) then
            e(i, c) = y(i, k) - sum(m%h(:, i) * x(:, c))
          else
            e(i, c) = bas(i, k, c - 1) - sum(m%h(:, i) * x(:, c))
          end if
        end do
        do i = 1, 3
          sie(i, c) = sum(m%si(:, i, k) * e(:, c))
        end do
        do i = 1, 4
          post(i) = x(i, c) + sum(m%kal(:, i, k) * e(:, c))
        end do
        do i = 1, 4
          x(i, c) = sum(m%stp(:, i, k) * post)
        end do
      end do
      do c = 1, 5
        do a = 1, 5
          g(a, c) = g(a, c) + sum(e(:, a) * sie(:, c))
        end do
      end do
      associate (s => m%si(:, :, k))
        logdet = logdet + log(s(1, 1) * (s(2, 2) * s(3, 3) - s(2, 3)**2) - s(1, 2) * (s(1, 2) * s(3, 3) - s(2, 3) * s(1, 3)) &
                              + s(1, 3) * (s(1, 2) * s(2, 3) - s(2, 2) * s(1, 3)))
      end associate
    end do
    do c = 2, 5                                      ! eliminate the nuisance columns
      do a = 1, 5
        if (a /= c) g(:, a) = g(:, a) - g(:, c) * (g(c, a) / g(c, c))
      end do
    end do
    l = 0.5_dp * (logdet - g(1, 1) - 3 * real(n, dp) * log(two_pi))
  end function loglik

  pure function lcg(k) result(v)                     ! bench/fortran/bench_support.f90, seed 10000019
    integer(int64), intent(in) :: k
    real(dp) :: v
    integer(int64), parameter :: a = 1103515245_int64, c = 12345_int64, md = 2147483648_int64
    integer(int64) :: h
    h = mod((k + 10000019_int64) * a + c, md)
    h = mod(h * (h / 4096 + 1), md)
    h = mod(h * a + c, md)
    h = mod(h * h / 65536, md)
    h = mod(h * a + c, md)
    v = real(h, dp) / 2147483648.0_dp
  end function lcg

  pure function between(lo, hi, u) result(v)
    real(dp), intent(in) :: lo, hi, u
    real(dp) :: v
    v = lo * exp(u * log(hi / lo))
  end function between

  pure function decode(u) result(th)
    real(dp), intent(in) :: u(n_par)
    real(dp) :: th(n_par)
    th = [between(10.0_dp, 50.0_dp, u(1)), between(1.0_dp, 20.0_dp, u(2)), between(0.05_dp, 2.0_dp, u(3)), &
          8 * (u(4:8) - 0.5_dp) * sd([1, 1, 2, 3, 3]), u(9:11) * sd]
  end function decode

  subroutine fit(best_th, best_l)                    ! differential evolution [P8]
    real(dp), intent(out) :: best_th(n_par), best_l
    real(dp) :: now(n_par, n_pop), nxt(n_par, n_pop), l(n_pop), ln(n_pop), v
    type(star_model) :: m                            ! private to each thread: ifx 2026.1 fails on a private allocatable
    integer :: g, i, c, best, a, b, forced, lead, ranked(n_top)
    logical :: free(n_pop)
    integer(int64) :: key
    !$omp parallel private(m, i, c, key, a, b, forced, lead, v, g)
    !$omp do schedule(static)
    do i = 1, n_pop
      do c = 1, n_par
        now(c, i) = lcg(int(i - 1, int64) * 11 + c - 1)
      end do
      l(i) = loglik(decode(now(:, i)), m)
    end do
    !$omp end do
    do g = 1, n_gen - 1
      !$omp single
      free = .true.
      do c = 1, n_top
        ranked(c) = maxloc(l, 1, free); free(ranked(c)) = .false.
      end do
      !$omp end single
      !$omp do schedule(static)
      do i = 1, n_pop
        key = 1000000_int64 * g + 100_int64 * (i - 1)
        a = int(lcg(key + 50) * n_pop) + 1; b = int(lcg(key + 51) * n_pop) + 1
        forced = int(lcg(key + 52) * 11) + 1; lead = ranked(int(lcg(key + 53) * n_top) + 1)
        do c = 1, n_par
          nxt(c, i) = now(c, i)
          if (lcg(key + c - 1) < 0.9_dp .or. c == forced) then
            v = now(c, i) + 0.6_dp * (now(c, lead) - now(c, i)) + 0.6_dp * (now(c, a) - now(c, b))
            nxt(c, i) = max(0.0_dp, min(1.0_dp, abs(v), 2 - v))
          end if
        end do
        ln(i) = loglik(decode(nxt(:, i)), m)
        if (.not. ln(i) > l(i)) then
          nxt(:, i) = now(:, i); ln(i) = l(i)
        end if
      end do
      !$omp end do
      !$omp single
      now = nxt; l = ln
      !$omp end single
    end do
    !$omp end parallel
    best = maxloc(l, 1)
    best_th = decode(now(:, best)); best_l = l(best)
  end subroutine fit

  ! z = K^-1 v for the joint covariance: whiten forwards, adjoint backwards [P4].
  subroutine solve(v, z)
    real(dp), intent(in) :: v(3, n)
    real(dp), intent(out) :: z(3, n)
    real(dp) :: x(4), post(4), adj(4), e(3), before(4)
    integer :: k, i
    x = 0
    do k = 1, n
      do i = 1, 3
        e(i) = v(i, k) - sum(star%h(:, i) * x)
      end do
      do i = 1, 3
        z(i, k) = sum(star%si(:, i, k) * e)
      end do
      do i = 1, 4
        post(i) = x(i) + sum(star%kal(:, i, k) * e)
      end do
      do i = 1, 4
        x(i) = sum(star%stp(:, i, k) * post)
      end do
    end do
    adj = 0
    do k = n, 1, -1
      do i = 1, 3
        z(i, k) = z(i, k) + sum(star%kal(i, :, k) * adj)
      end do
      do i = 1, 4
        before(i) = adj(i) - sum(star%h(i, :) * z(:, k))
      end do
      if (k == 1) exit
      do i = 1, 4
        adj(i) = sum(star%stp(i, :, k - 1) * before)
      end do
    end do
  end subroutine solve

  subroutine nuisance()                              ! [P5]
    real(dp) :: g(4, 8), by(4), piv(8)
    integer :: a, c
    call solve(y, ky)
    do c = 1, 4
      call solve(bas(:, :, c), kb(:, :, c))
    end do
    g = 0
    do c = 1, 4
      g(c, 4 + c) = 1
      by(c) = sum(kb(:, :, c) * y)
      do a = 1, 4
        g(a, c) = sum(bas(:, :, a) * kb(:, :, c))
      end do
    end do
    do c = 1, 4                                      ! Gauss-Jordan; positive definite, no pivoting
      piv = g(c, :) / g(c, c)
      do a = 1, 4
        if (a /= c) g(a, :) = g(a, :) - g(a, c) * piv
      end do
      g(c, :) = piv
    end do
    g_inv = g(:, 5:8)
    beta = matmul(g_inv, by)
    chi2 = sum(y * ky) - dot_product(by, beta)
    z_rv = ky(1, :) - matmul(kb(1, :, :), beta)
  end subroutine nuisance

  ! The RV block of K^-1 as four-term generators, the activity series absorbed [P6].
  subroutine absorb()
    real(dp) :: info(4, 4), pf(4, 4), sh(4, 3), imkh(4, 4), iu(4), nxt(4, 4)
    integer :: k, i, j
    info = 0
    do k = n, 1, -1
      associate (h => star%h, si => star%si(:, :, k), kal => star%kal(:, :, k), stp => star%stp(:, :, k))
        do i = 1, 4                                  ! imkh(j, i) = (I - K H)(i, j)
          do j = 1, 4
            imkh(j, i) = merge(1.0_dp, 0.0_dp, i == j) - sum(kal(:, i) * h(j, :))
          end do
        end do
        do i = 1, 4                                  ! f_loop(j, i, k) = F(i, j)
          do j = 1, 4
            f_loop(j, i, k) = sum(stp(:, i) * imkh(j, :))
          end do
          u_in(i, k) = sum(stp(:, i) * kal(1, :))
        end do
        iu = matmul(info, u_in(:, k))
        delta(k) = si(1, 1) + dot_product(u_in(:, k), iu)
        do i = 1, 4
          alpha2(i, k) = 2 * (sum(f_loop(i, :, k) * iu) - sum(h(i, :) * si(:, 1)))
        end do
        pf = matmul(info, transpose(f_loop(:, :, k)))
        sh = matmul(h, si)
        nxt = matmul(sh, transpose(h)) + matmul(f_loop(:, :, k), pf)
        info = nxt
      end associate
    end do
  end subroutine absorb

  ! One block of frequencies: likelihood gain z0 and the two amplitudes of each [P5, P7].
  subroutine scan(b)
    integer, intent(in) :: b
    real(dp), dimension(n_lanes, 4) :: xr, xi, vr_, vi_
    real(dp), dimension(n_lanes) :: ar, br_, bi, yr, yi
    real(dp) :: ca, sa, ang, f0, er, ei, gr, gi, n1r, n2r, n3r, n4r, n1i, n2i, n3i, n4i
    real(dp) :: a, cr, ci, gvr, gvi, den, p, q
    integer :: k, j, i, l
    f0 = f_lo + df * real((b - 1) * n_lanes, dp)
    xr = 0; xi = 0; vr_ = 0; vi_ = 0; ar = 0; br_ = 0; bi = 0; yr = 0; yi = 0
    do k = 1, n
      ang = two_pi * f0 * (t(k) - t_mean); ca = cos(ang); sa = sin(ang)
      !$omp simd private(er, ei, gr, gi, n1r, n2r, n3r, n4r, n1i, n2i, n3i, n4i)
      do j = 1, n_lanes
        er = ca * cf(j, k) - sa * sf(j, k); ei = ca * sf(j, k) + sa * cf(j, k)
        gr = delta(k) * er + alpha2(1, k) * xr(j, 1) + alpha2(2, k) * xr(j, 2) + alpha2(3, k) * xr(j, 3) + alpha2(4, k) * xr(j, 4)
        gi = delta(k) * ei + alpha2(1, k) * xi(j, 1) + alpha2(2, k) * xi(j, 2) + alpha2(3, k) * xi(j, 3) + alpha2(4, k) * xi(j, 4)
        ar(j) = ar(j) + er * gr + ei * gi
        br_(j) = br_(j) + er * gr - ei * gi
        bi(j) = bi(j) + er * gi + ei * gr
        n1r = f_loop(1,1,k)*xr(j,1) + f_loop(2,1,k)*xr(j,2) + f_loop(3,1,k)*xr(j,3) + f_loop(4,1,k)*xr(j,4) + u_in(1,k)*er
        n2r = f_loop(1,2,k)*xr(j,1) + f_loop(2,2,k)*xr(j,2) + f_loop(3,2,k)*xr(j,3) + f_loop(4,2,k)*xr(j,4) + u_in(2,k)*er
        n3r = f_loop(1,3,k)*xr(j,1) + f_loop(2,3,k)*xr(j,2) + f_loop(3,3,k)*xr(j,3) + f_loop(4,3,k)*xr(j,4) + u_in(3,k)*er
        n4r = f_loop(1,4,k)*xr(j,1) + f_loop(2,4,k)*xr(j,2) + f_loop(3,4,k)*xr(j,3) + f_loop(4,4,k)*xr(j,4) + u_in(4,k)*er
        n1i = f_loop(1,1,k)*xi(j,1) + f_loop(2,1,k)*xi(j,2) + f_loop(3,1,k)*xi(j,3) + f_loop(4,1,k)*xi(j,4) + u_in(1,k)*ei
        n2i = f_loop(1,2,k)*xi(j,1) + f_loop(2,2,k)*xi(j,2) + f_loop(3,2,k)*xi(j,3) + f_loop(4,2,k)*xi(j,4) + u_in(2,k)*ei
        n3i = f_loop(1,3,k)*xi(j,1) + f_loop(2,3,k)*xi(j,2) + f_loop(3,3,k)*xi(j,3) + f_loop(4,3,k)*xi(j,4) + u_in(3,k)*ei
        n4i = f_loop(1,4,k)*xi(j,1) + f_loop(2,4,k)*xi(j,2) + f_loop(3,4,k)*xi(j,3) + f_loop(4,4,k)*xi(j,4) + u_in(4,k)*ei
        xr(j, 1) = n1r; xr(j, 2) = n2r; xr(j, 3) = n3r; xr(j, 4) = n4r
        xi(j, 1) = n1i; xi(j, 2) = n2i; xi(j, 3) = n3i; xi(j, 4) = n4i
        vr_(j, 1) = vr_(j, 1) + kb(1, k, 1) * er; vi_(j, 1) = vi_(j, 1) + kb(1, k, 1) * ei
        vr_(j, 2) = vr_(j, 2) + kb(1, k, 2) * er; vi_(j, 2) = vi_(j, 2) + kb(1, k, 2) * ei
        vr_(j, 3) = vr_(j, 3) + kb(1, k, 3) * er; vi_(j, 3) = vi_(j, 3) + kb(1, k, 3) * ei
        vr_(j, 4) = vr_(j, 4) + kb(1, k, 4) * er; vi_(j, 4) = vi_(j, 4) + kb(1, k, 4) * ei
        yr(j) = yr(j) + z_rv(k) * er; yi(j) = yi(j) + z_rv(k) * ei
      end do
    end do
    do j = 1, n_lanes
      a = ar(j); cr = br_(j); ci = bi(j)
      do i = 1, 4
        gvr = 0; gvi = 0
        do l = 1, 4
          gvr = gvr + g_inv(l, i) * vr_(j, l); gvi = gvi + g_inv(l, i) * vi_(j, l)
        end do
        a = a - vr_(j, i) * gvr - vi_(j, i) * gvi
        cr = cr - vr_(j, i) * gvr + vi_(j, i) * gvi
        ci = ci - vr_(j, i) * gvi - vi_(j, i) * gvr
      end do
      den = a * a - cr * cr - ci * ci
      p = 2 * (a * yr(j) - cr * yr(j) - ci * yi(j)) / den
      q = 2 * (a * yi(j) - ci * yr(j) + cr * yi(j)) / den
      found_at(j, b, 1) = 0.5_dp * (p * yr(j) + q * yi(j)); found_at(j, b, 2) = p; found_at(j, b, 3) = q
    end do
  end subroutine scan

end program rvsearch
