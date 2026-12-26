// Written by tools/blade-math/generate.py; do not edit. The constants of blade_math.h, as the bits of doubles.
#pragma once
#include <stdint.h>
// 8 / ln 2
#define BMK_EXP_INVSTEP 0x40271547652b82feull
// ln 2 / 8, 39 bits
#define BMK_EXP_STEPHI 0x3fb62e42fefa4000ull
// ln 2 / 8 less those
#define BMK_EXP_STEPLO 0xbd18432a1b0e2634ull
// exp(r) = 1 + r + r^2 P(r), |r| <= ln2/16; error 2^-58.26
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_exp_c[6] = {
  0x3fe000000000010full, 0x3fc5555555555663ull, 0x3fa55555547f8c65ull, 0x3f811111107bf558ull, 0x3f56c1cc140a4698ull,
  0x3f2a0207da8a44cdull,
};
#define BMK_EXP_C0 0x3fe000000000010full
#define BMK_EXP_C1 0x3fc5555555555663ull
#define BMK_EXP_C2 0x3fa55555547f8c65ull
#define BMK_EXP_C3 0x3f811111107bf558ull
#define BMK_EXP_C4 0x3f56c1cc140a4698ull
#define BMK_EXP_C5 0x3f2a0207da8a44cdull
// 2^(i/8) rounded, as bits, less i/8 of an exponent
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_exp_t[8] = {
  0x3ff0000000000000ull, 0x3fef72b83c7d517bull, 0x3fef06fe0a31b715ull, 0x3feebfdad5362a27ull, 0x3feea09e667f3bcdull,
  0x3feeace5422aa0dbull, 0x3feee89f995ad3adull, 0x3fef5818dcfba487ull,
};
#define BMK_EXP_T0 0x3ff0000000000000ull
#define BMK_EXP_T1 0x3fef72b83c7d517bull
#define BMK_EXP_T2 0x3fef06fe0a31b715ull
#define BMK_EXP_T3 0x3feebfdad5362a27ull
#define BMK_EXP_T4 0x3feea09e667f3bcdull
#define BMK_EXP_T5 0x3feeace5422aa0dbull
#define BMK_EXP_T6 0x3feee89f995ad3adull
#define BMK_EXP_T7 0x3fef5818dcfba487ull
// 2^(i/8) over the rounded one, less 1
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_exp_tlo[8] = {
  0x0000000000000000ull, 0xbc801b15eaa59348ull, 0x3c834d754db0abb6ull, 0x3c7690cebb7aafb0ull, 0xbc93b3efbf5e2228ull,
  0x3c8db72fc1f0eab4ull, 0x3c8c1a7792cb3387ull, 0x3c74a385a63d07a7ull,
};
#define BMK_EXP_TLO0 0x0000000000000000ull
#define BMK_EXP_TLO1 0xbc801b15eaa59348ull
#define BMK_EXP_TLO2 0x3c834d754db0abb6ull
#define BMK_EXP_TLO3 0x3c7690cebb7aafb0ull
#define BMK_EXP_TLO4 0xbc93b3efbf5e2228ull
#define BMK_EXP_TLO5 0x3c8db72fc1f0eab4ull
#define BMK_EXP_TLO6 0x3c8c1a7792cb3387ull
#define BMK_EXP_TLO7 0x3c74a385a63d07a7ull
// the two columns side by side
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_exp_tt[16] = {
  0x3ff0000000000000ull, 0x0000000000000000ull, 0x3fef72b83c7d517bull, 0xbc801b15eaa59348ull, 0x3fef06fe0a31b715ull,
  0x3c834d754db0abb6ull, 0x3feebfdad5362a27ull, 0x3c7690cebb7aafb0ull, 0x3feea09e667f3bcdull, 0xbc93b3efbf5e2228ull,
  0x3feeace5422aa0dbull, 0x3c8db72fc1f0eab4ull, 0x3feee89f995ad3adull, 0x3c8c1a7792cb3387ull, 0x3fef5818dcfba487ull,
  0x3c74a385a63d07a7ull,
};
// ln 2, a multiple of 2^-42
#define BMK_LOG_LN2HI 0x3fe62e42fefa3800ull
// ln 2 less that
#define BMK_LOG_LN2LO 0x3d2ef35793c76730ull
// log1p(r) = r + r^2 P(r), -0.007812 <= r <= 0.01562; relative error 2^-59.24
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_log_c[7] = {
  0xbfe0000000000005ull, 0x3fd55555555555bdull, 0xbfcfffffffed63f1ull, 0x3fc999999735b0d2ull, 0xbfc55559d387b14cull,
  0x3fc24a06d4246fc0ull, 0xbfbf81949ba4d7e4ull,
};
#define BMK_LOG_C0 0xbfe0000000000005ull
#define BMK_LOG_C1 0x3fd55555555555bdull
#define BMK_LOG_C2 0xbfcfffffffed63f1ull
#define BMK_LOG_C3 0x3fc999999735b0d2ull
#define BMK_LOG_C4 0xbfc55559d387b14cull
#define BMK_LOG_C5 0x3fc24a06d4246fc0ull
#define BMK_LOG_C6 0xbfbf81949ba4d7e4ull
// 1/c
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_log_invc[64] = {
  0x3ff7242880e31486ull, 0x3ff6e1f76cbe99f1ull, 0x3ff6a13cd1cb902aull, 0x3ff661ec6d791717ull, 0x3ff623fa79c2c044ull,
  0x3ff5e75bb9b55081ull, 0x3ff5ac056b39cc29ull, 0x3ff571ed3cbe7227ull, 0x3ff539094a8f4dfcull, 0x3ff50150158fad79ull,
  0x3ff4cab8876a260cull, 0x3ff49539e51f91d4ull, 0x3ff460cbc8936216ull, 0x3ff42d6628003b13ull, 0x3ff3fb014003d5a1ull,
  0x3ff3c995a5b60f1dull, 0x3ff3991c2daea59bull, 0x3ff3698df4f25edbull, 0x3ff33ae45c44d1a9ull, 0x3ff30d19053b8612ull,
  0x3ff2e025c08344c9ull, 0x3ff2b404ad33f55dull, 0x3ff288b0131733f3ull, 0x3ff25e227122dffaull, 0x3ff2345678b8f20full,
  0x3ff20b470e58fb69ull, 0x3ff1e2ef3ca6371eull, 0x3ff1bb4a41339ebdull, 0x3ff19453810f1900ull, 0x3ff16e068a66fdb3ull,
  0x3ff1485f108b8c88ull, 0x3ff12358e779599dull, 0x3ff0fef012451f0eull, 0x3ff0db20aa4cac37ull, 0x3ff0b7e6ec37f186ull,
  0x3ff0953f3a5e056full, 0x3ff073260a70be8aull, 0x3ff05197f867d700ull, 0x3ff03091b690906cull, 0x3ff0000000000000ull,
  0x3ff0000000000000ull, 0x3fef44659eb397f9ull, 0x3feecc07b56f6202ull, 0x3fee573ac9a69311ull, 0x3fede5d6e46ca3d7ull,
  0x3fed77b655256bc5ull, 0x3fed0cb5916cf2bdull, 0x3feca4b3073b3126ull, 0x3fec3f8f027ec6ecull, 0x3febdd2b8a6b8b3dull,
  0x3feb7d6c4089766full, 0x3feb20364130997aull, 0x3feac5701bd9ec5dull, 0x3fea6d01a7a2757cull, 0x3fea16d3fbc5ac4full,
  0x3fe9c2d151aac703ull, 0x3fe970e4f87746acull, 0x3fe920fb4bdfb348ull, 0x3fe8d3018d797aabull, 0x3fe886e5f12a9a61ull,
  0x3fe83c977ad15d27ull, 0x3fe7f405fdcfde8eull, 0x3fe7ad22093932ceull, 0x3fe767dce58c77eaull,
};
// log c, off by 2^-67.03 at most
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_log_logc[64] = {
  0xbfd79e266cf10000ull, 0xbfd6e60eead43000ull, 0xbfd630030c8e6000ull, 0xbfd57bf75ccf1000ull, 0xbfd4c9e0a60e2000ull,
  0xbfd419b42673b000ull, 0xbfd36b677764c000ull, 0xbfd2bef07e24f000ull, 0xbfd2144571e6e000ull, 0xbfd16b5ccd5ec000ull,
  0xbfd0c42d68342000ull, 0xbfd01eae5a94f000ull, 0xbfcef5ade8bac000ull, 0xbfcdb13dbe960000ull, 0xbfcc6ffbc908a000ull,
  0xbfcb31d85f4d8000ull, 0xbfc9f6c411654000ull, 0xbfc8beaff2572000ull, 0xbfc7898d8b6e6000ull, 0xbfc6574ed9b40000ull,
  0xbfc527e5e61be000ull, 0xbfc3fb45a6f4c000ull, 0xbfc2d161105ec000ull, 0xbfc1aa2b828f0000ull, 0xbfc08598b672a000ull,
  0xbfbec7399e988000ull, 0xbfbc885815c74000ull, 0xbfba4e764e0b0000ull, 0xbfb8197e36acc000ull, 0xbfb5e95a5e604000ull,
  0xbfb3bdf5cce50000ull, 0xbfb1973bd2eb0000ull, 0xbfaeea31e6690000ull, 0xbfaaaef305d40000ull, 0xbfa67c94f5060000ull,
  0xbfa252f359a40000ull, 0xbf9c63d2f5ff0000ull, 0xbf9432a9490c0000ull, 0xbf88244959f80000ull, 0x0000000000000000ull,
  0x0000000000000000ull, 0x3f97b91afa5c0000ull, 0x3fa39e8791a30000ull, 0x3fab42dd663e8000ull, 0x3fb16536eac14000ull,
  0x3fb51b073b510000ull, 0x3fb8c345c4a18000ull, 0x3fbc5e547ebac000ull, 0x3fbfec912b3f0000ull, 0x3fc1b72ad1516000ull,
  0x3fc371fc139e8000ull, 0x3fc526e5e0046000ull, 0x3fc6d60fe1efe000ull, 0x3fc87fa06125e000ull, 0x3fca23bc14a0e000ull,
  0x3fcbc28666650000ull, 0x3fcd5c216937a000ull, 0x3fcef0adc160e000ull, 0x3fd0402593f7a000ull, 0x3fd1058bf8632000ull,
  0x3fd1c898c118c000ull, 0x3fd2895a11b72000ull, 0x3fd347dd99a9e000ull, 0x3fd4043082da9000ull,
};
// the two columns side by side
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_log_tt[128] = {
  0x3ff7242880e31486ull, 0xbfd79e266cf10000ull, 0x3ff6e1f76cbe99f1ull, 0xbfd6e60eead43000ull, 0x3ff6a13cd1cb902aull,
  0xbfd630030c8e6000ull, 0x3ff661ec6d791717ull, 0xbfd57bf75ccf1000ull, 0x3ff623fa79c2c044ull, 0xbfd4c9e0a60e2000ull,
  0x3ff5e75bb9b55081ull, 0xbfd419b42673b000ull, 0x3ff5ac056b39cc29ull, 0xbfd36b677764c000ull, 0x3ff571ed3cbe7227ull,
  0xbfd2bef07e24f000ull, 0x3ff539094a8f4dfcull, 0xbfd2144571e6e000ull, 0x3ff50150158fad79ull, 0xbfd16b5ccd5ec000ull,
  0x3ff4cab8876a260cull, 0xbfd0c42d68342000ull, 0x3ff49539e51f91d4ull, 0xbfd01eae5a94f000ull, 0x3ff460cbc8936216ull,
  0xbfcef5ade8bac000ull, 0x3ff42d6628003b13ull, 0xbfcdb13dbe960000ull, 0x3ff3fb014003d5a1ull, 0xbfcc6ffbc908a000ull,
  0x3ff3c995a5b60f1dull, 0xbfcb31d85f4d8000ull, 0x3ff3991c2daea59bull, 0xbfc9f6c411654000ull, 0x3ff3698df4f25edbull,
  0xbfc8beaff2572000ull, 0x3ff33ae45c44d1a9ull, 0xbfc7898d8b6e6000ull, 0x3ff30d19053b8612ull, 0xbfc6574ed9b40000ull,
  0x3ff2e025c08344c9ull, 0xbfc527e5e61be000ull, 0x3ff2b404ad33f55dull, 0xbfc3fb45a6f4c000ull, 0x3ff288b0131733f3ull,
  0xbfc2d161105ec000ull, 0x3ff25e227122dffaull, 0xbfc1aa2b828f0000ull, 0x3ff2345678b8f20full, 0xbfc08598b672a000ull,
  0x3ff20b470e58fb69ull, 0xbfbec7399e988000ull, 0x3ff1e2ef3ca6371eull, 0xbfbc885815c74000ull, 0x3ff1bb4a41339ebdull,
  0xbfba4e764e0b0000ull, 0x3ff19453810f1900ull, 0xbfb8197e36acc000ull, 0x3ff16e068a66fdb3ull, 0xbfb5e95a5e604000ull,
  0x3ff1485f108b8c88ull, 0xbfb3bdf5cce50000ull, 0x3ff12358e779599dull, 0xbfb1973bd2eb0000ull, 0x3ff0fef012451f0eull,
  0xbfaeea31e6690000ull, 0x3ff0db20aa4cac37ull, 0xbfaaaef305d40000ull, 0x3ff0b7e6ec37f186ull, 0xbfa67c94f5060000ull,
  0x3ff0953f3a5e056full, 0xbfa252f359a40000ull, 0x3ff073260a70be8aull, 0xbf9c63d2f5ff0000ull, 0x3ff05197f867d700ull,
  0xbf9432a9490c0000ull, 0x3ff03091b690906cull, 0xbf88244959f80000ull, 0x3ff0000000000000ull, 0x0000000000000000ull,
  0x3ff0000000000000ull, 0x0000000000000000ull, 0x3fef44659eb397f9ull, 0x3f97b91afa5c0000ull, 0x3feecc07b56f6202ull,
  0x3fa39e8791a30000ull, 0x3fee573ac9a69311ull, 0x3fab42dd663e8000ull, 0x3fede5d6e46ca3d7ull, 0x3fb16536eac14000ull,
  0x3fed77b655256bc5ull, 0x3fb51b073b510000ull, 0x3fed0cb5916cf2bdull, 0x3fb8c345c4a18000ull, 0x3feca4b3073b3126ull,
  0x3fbc5e547ebac000ull, 0x3fec3f8f027ec6ecull, 0x3fbfec912b3f0000ull, 0x3febdd2b8a6b8b3dull, 0x3fc1b72ad1516000ull,
  0x3feb7d6c4089766full, 0x3fc371fc139e8000ull, 0x3feb20364130997aull, 0x3fc526e5e0046000ull, 0x3feac5701bd9ec5dull,
  0x3fc6d60fe1efe000ull, 0x3fea6d01a7a2757cull, 0x3fc87fa06125e000ull, 0x3fea16d3fbc5ac4full, 0x3fca23bc14a0e000ull,
  0x3fe9c2d151aac703ull, 0x3fcbc28666650000ull, 0x3fe970e4f87746acull, 0x3fcd5c216937a000ull, 0x3fe920fb4bdfb348ull,
  0x3fcef0adc160e000ull, 0x3fe8d3018d797aabull, 0x3fd0402593f7a000ull, 0x3fe886e5f12a9a61ull, 0x3fd1058bf8632000ull,
  0x3fe83c977ad15d27ull, 0x3fd1c898c118c000ull, 0x3fe7f405fdcfde8eull, 0x3fd2895a11b72000ull, 0x3fe7ad22093932ceull,
  0x3fd347dd99a9e000ull, 0x3fe767dce58c77eaull, 0x3fd4043082da9000ull,
};
// 2 / pi
#define BMK_SIN_INVPIO2 0x3fe45f306dc9c883ull
// pi / 2, 51 bits: x - n * this is exact for |x| <= 2^20
#define BMK_SIN_PIO2_1 0x3ff921fb54442d18ull
// the next 33 bits: n * this is exact
#define BMK_SIN_PIO2_2 0x3c91a62633100000ull
// the rest
#define BMK_SIN_PIO2_3 0x3a71701b839a2520ull
// pi / 2 rounded
#define BMK_SIN_PIO2_H 0x3ff921fb54442d18ull
// pi / 2 less that
#define BMK_SIN_PIO2_L 0x3c91a62633145c07ull
// sin(r) = r + r z P(z), z = r^2, |r| <= pi/4; relative error 2^-57.21
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_sin_s[6] = {
  0xbfc5555555555549ull, 0x3f8111111110f87aull, 0xbf2a01a019c118e4ull, 0x3ec71de3577a6c0bull, 0xbe5ae5e662b44ba5ull,
  0x3de5d92fc01b5adeull,
};
#define BMK_SIN_S0 0xbfc5555555555549ull
#define BMK_SIN_S1 0x3f8111111110f87aull
#define BMK_SIN_S2 0xbf2a01a019c118e4ull
#define BMK_SIN_S3 0x3ec71de3577a6c0bull
#define BMK_SIN_S4 0xbe5ae5e662b44ba5ull
#define BMK_SIN_S5 0x3de5d92fc01b5adeull
// cos(r) = 1 - z/2 + z^2 P(z); error 2^-59.96
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_sin_c[6] = {
  0x3fa555555555554cull, 0xbf56c16c16c1517full, 0x3efa01a019cb1d71ull, 0xbe927e4f80a02ed0ull, 0x3e21ee9ebf5ad3b6ull,
  0xbda8faea2f5f9da9ull,
};
#define BMK_SIN_C0 0x3fa555555555554cull
#define BMK_SIN_C1 0xbf56c16c16c1517full
#define BMK_SIN_C2 0x3efa01a019cb1d71ull
#define BMK_SIN_C3 0xbe927e4f80a02ed0ull
#define BMK_SIN_C4 0x3e21ee9ebf5ad3b6ull
#define BMK_SIN_C5 0xbda8faea2f5f9da9ull
// 64 zeros, then the binary digits of 2 / pi
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_sin_2opi[22] = {
  0x0000000000000000ull, 0xa2f9836e4e441529ull, 0xfc2757d1f534ddc0ull, 0xdb6295993c439041ull, 0xfe5163abdebbc561ull,
  0xb7246e3a424dd2e0ull, 0x06492eea09d1921cull, 0xfe1deb1cb129a73eull, 0xe88235f52ebb4484ull, 0xe99c7026b45f7e41ull,
  0x3991d639835339f4ull, 0x9c845f8bbdf9283bull, 0x1ff897ffde05980full, 0xef2f118b5a0a6d1full, 0x6d367ecf27cb09b7ull,
  0x4f463f669e5fea2dull, 0x7527bac7ebe5f17bull, 0x3d0739f78a5292eaull, 0x6bfb5fb11f8d5d08ull, 0x56033046fc7b6babull,
  0xf0cfbc209af4361dull, 0xa9e391615ee61b08ull,
};
// log1p(r) = r - r^2/2 + r^3 P(r), |r| <= 0.01562; relative error 2^-69.7
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_pow_c[8] = {
  0x3fd5555555555555ull, 0xbfcffffffffffffeull, 0x3fc99999999a1745ull, 0xbfc5555555563509ull, 0x3fc249247a82371aull,
  0xbfbfffffbfc58993ull, 0x3fbc755203eb7555ull, 0xbfb99d766e29d66cull,
};
#define BMK_POW_C0 0x3fd5555555555555ull
#define BMK_POW_C1 0xbfcffffffffffffeull
#define BMK_POW_C2 0x3fc99999999a1745ull
#define BMK_POW_C3 0xbfc5555555563509ull
#define BMK_POW_C4 0x3fc249247a82371aull
#define BMK_POW_C5 0xbfbfffffbfc58993ull
#define BMK_POW_C6 0x3fbc755203eb7555ull
#define BMK_POW_C7 0xbfb99d766e29d66cull
// 1/c, seven bits
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_pow_invc[64] = {
  0x3ff7400000000000ull, 0x3ff7000000000000ull, 0x3ff6c00000000000ull, 0x3ff6800000000000ull, 0x3ff6400000000000ull,
  0x3ff6000000000000ull, 0x3ff5c00000000000ull, 0x3ff5800000000000ull, 0x3ff5400000000000ull, 0x3ff5000000000000ull,
  0x3ff4c00000000000ull, 0x3ff4800000000000ull, 0x3ff4800000000000ull, 0x3ff4400000000000ull, 0x3ff4000000000000ull,
  0x3ff3c00000000000ull, 0x3ff3800000000000ull, 0x3ff3800000000000ull, 0x3ff3400000000000ull, 0x3ff3000000000000ull,
  0x3ff3000000000000ull, 0x3ff2c00000000000ull, 0x3ff2800000000000ull, 0x3ff2400000000000ull, 0x3ff2400000000000ull,
  0x3ff2000000000000ull, 0x3ff2000000000000ull, 0x3ff1c00000000000ull, 0x3ff1800000000000ull, 0x3ff1800000000000ull,
  0x3ff1400000000000ull, 0x3ff1400000000000ull, 0x3ff1000000000000ull, 0x3ff0c00000000000ull, 0x3ff0c00000000000ull,
  0x3ff0800000000000ull, 0x3ff0800000000000ull, 0x3ff0400000000000ull, 0x3ff0400000000000ull, 0x3ff0000000000000ull,
  0x3ff0000000000000ull, 0x3fef400000000000ull, 0x3feec00000000000ull, 0x3fee400000000000ull, 0x3fee000000000000ull,
  0x3fed800000000000ull, 0x3fed000000000000ull, 0x3fecc00000000000ull, 0x3fec400000000000ull, 0x3febc00000000000ull,
  0x3feb800000000000ull, 0x3feb400000000000ull, 0x3feac00000000000ull, 0x3fea800000000000ull, 0x3fea000000000000ull,
  0x3fe9c00000000000ull, 0x3fe9800000000000ull, 0x3fe9400000000000ull, 0x3fe8c00000000000ull, 0x3fe8800000000000ull,
  0x3fe8400000000000ull, 0x3fe8000000000000ull, 0x3fe7c00000000000ull, 0x3fe7800000000000ull,
};
// log c, a multiple of 2^-42
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_pow_logc[64] = {
  0xbfd7eaf83b82b000ull, 0xbfd739d7f6bbd000ull, 0xbfd686c81e9b1000ull, 0xbfd5d1bdbf581000ull, 0xbfd51aad872e0000ull,
  0xbfd4618bc21c6000ull, 0xbfd3a64c55694000ull, 0xbfd2e8e2bae12000ull, 0xbfd22941fbcf8000ull, 0xbfd1675cababa000ull,
  0xbfd0a324e2739000ull, 0xbfcfb9186d5e4000ull, 0xbfcfb9186d5e4000ull, 0xbfce27076e2b0000ull, 0xbfcc8ff7c79aa000ull,
  0xbfcaf3c94e80c000ull, 0xbfc9525a9cf46000ull, 0xbfc9525a9cf46000ull, 0xbfc7ab890210e000ull, 0xbfc5ff3070a7a000ull,
  0xbfc5ff3070a7a000ull, 0xbfc44d2b6ccb8000ull, 0xbfc29552f8200000ull, 0xbfc0d77e7cd08000ull, 0xbfc0d77e7cd08000ull,
  0xbfbe27076e2b0000ull, 0xbfbe27076e2b0000ull, 0xbfba926d3a4ac000ull, 0xbfb6f0d28ae58000ull, 0xbfb6f0d28ae58000ull,
  0xbfb341d7961bc000ull, 0xbfb341d7961bc000ull, 0xbfaf0a30c0118000ull, 0xbfa77458f6330000ull, 0xbfa77458f6330000ull,
  0xbf9f829b0e780000ull, 0xbf9f829b0e780000ull, 0xbf8fc0a8b0fc0000ull, 0xbf8fc0a8b0fc0000ull, 0x0000000000000000ull,
  0x0000000000000000ull, 0x3f98492528c90000ull, 0x3fa466aed42e0000ull, 0x3faccb73cddd8000ull, 0x3fb08598b59e4000ull,
  0x3fb4d3115d208000ull, 0x3fb9335e5d594000ull, 0x3fbb6ac88dad4000ull, 0x3fbfe89139dbc000ull, 0x3fc23d712a49c000ull,
  0x3fc365fcb015a000ull, 0x3fc4913d8333c000ull, 0x3fc6f0128b756000ull, 0x3fc823c16551a000ull, 0x3fca93ed3c8ae000ull,
  0x3fcbd087383be000ull, 0x3fcd1037f2656000ull, 0x3fce530effe72000ull, 0x3fd07138604d6000ull, 0x3fd1178e8227e000ull,
  0x3fd1bf99635a7000ull, 0x3fd269621134e000ull, 0x3fd314f1e1d36000ull, 0x3fd3c25277333000ull,
};
// log c less that
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_pow_logclo[64] = {
  0x3cee4da62d0c25adull, 0xbcba7389314feb50ull, 0xbd32bb110af84054ull, 0x3d38d6bdc9c7c238ull, 0x3d3f4bd8db0a7cc1ull,
  0x3d13d82f484c84ccull, 0xbd37a71cbcd735d0ull, 0x3d267b1e99b72bd8ull, 0x3d3a6976f5eb0963ull, 0xbd38380e731f55c4ull,
  0xbd0c6bee7ef4030eull, 0x3d0d572aab993c87ull, 0x3d0d572aab993c87ull, 0x3d3a342c2af0003cull, 0x3d27794f689f8434ull,
  0x3cba4e633fcd9066ull, 0x3d3297137d9f158full, 0x3d3297137d9f158full, 0x3d2bdb9072534a58ull, 0x3d38586f183bebf2ull,
  0x3d38586f183bebf2ull, 0x3d170cc16135783cull, 0x3d35b967f4471dfcull, 0xbd3cb2cd2ee2f482ull, 0xbd3cb2cd2ee2f482ull,
  0x3d2a342c2af0003cull, 0x3d2a342c2af0003cull, 0xbd3563650bd22a9cull, 0x3d34b4641b664613ull, 0x3d34b4641b664613ull,
  0xbd31d09299837610ull, 0xbd31d09299837610ull, 0x3d2d599e83368e91ull, 0x3d3181dce586af09ull, 0x3d3181dce586af09ull,
  0xbd2980267c7e09e4ull, 0xbd2980267c7e09e4ull, 0xbcdf1e7cf6d3a69cull, 0xbcdf1e7cf6d3a69cull, 0x0000000000000000ull,
  0x0000000000000000ull, 0xbd2aa0ba325a0c34ull, 0xbd2c167375bdfd28ull, 0x3d3965c36e09f5feull, 0xbd17e5dd7009902cull,
  0xbcf53a2582f4e1efull, 0x3d23115c3abd47daull, 0x3d3b1bdff50225c7ull, 0x3d356594d82f7a82ull, 0x3d100d238fd3df5cull,
  0xbd3fd3a0afb9691bull, 0xbd353e43558124c4ull, 0x3d3577390d31ef0full, 0x3d1e0ddb9a631e83ull, 0xbd28724350562169ull,
  0xbd2d4bc4595412b6ull, 0xbd084a7e75b6f6e4ull, 0xbd3fdbdbb13f7c18ull, 0xbd3e76324e912b17ull, 0x3d31ef78ce2d07f2ull,
  0xbd31ac89575c2125ull, 0xbd31b61f10522625ull, 0xbd28e27ad3213cb8ull, 0x3d183b54b606bd5cull,
};
// 1/c, log c and its rest side by side, and a filler
static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_pow_tt[256] = {
  0x3ff7400000000000ull, 0xbfd7eaf83b82b000ull, 0x3cee4da62d0c25adull, 0x0000000000000000ull, 0x3ff7000000000000ull,
  0xbfd739d7f6bbd000ull, 0xbcba7389314feb50ull, 0x0000000000000000ull, 0x3ff6c00000000000ull, 0xbfd686c81e9b1000ull,
  0xbd32bb110af84054ull, 0x0000000000000000ull, 0x3ff6800000000000ull, 0xbfd5d1bdbf581000ull, 0x3d38d6bdc9c7c238ull,
  0x0000000000000000ull, 0x3ff6400000000000ull, 0xbfd51aad872e0000ull, 0x3d3f4bd8db0a7cc1ull, 0x0000000000000000ull,
  0x3ff6000000000000ull, 0xbfd4618bc21c6000ull, 0x3d13d82f484c84ccull, 0x0000000000000000ull, 0x3ff5c00000000000ull,
  0xbfd3a64c55694000ull, 0xbd37a71cbcd735d0ull, 0x0000000000000000ull, 0x3ff5800000000000ull, 0xbfd2e8e2bae12000ull,
  0x3d267b1e99b72bd8ull, 0x0000000000000000ull, 0x3ff5400000000000ull, 0xbfd22941fbcf8000ull, 0x3d3a6976f5eb0963ull,
  0x0000000000000000ull, 0x3ff5000000000000ull, 0xbfd1675cababa000ull, 0xbd38380e731f55c4ull, 0x0000000000000000ull,
  0x3ff4c00000000000ull, 0xbfd0a324e2739000ull, 0xbd0c6bee7ef4030eull, 0x0000000000000000ull, 0x3ff4800000000000ull,
  0xbfcfb9186d5e4000ull, 0x3d0d572aab993c87ull, 0x0000000000000000ull, 0x3ff4800000000000ull, 0xbfcfb9186d5e4000ull,
  0x3d0d572aab993c87ull, 0x0000000000000000ull, 0x3ff4400000000000ull, 0xbfce27076e2b0000ull, 0x3d3a342c2af0003cull,
  0x0000000000000000ull, 0x3ff4000000000000ull, 0xbfcc8ff7c79aa000ull, 0x3d27794f689f8434ull, 0x0000000000000000ull,
  0x3ff3c00000000000ull, 0xbfcaf3c94e80c000ull, 0x3cba4e633fcd9066ull, 0x0000000000000000ull, 0x3ff3800000000000ull,
  0xbfc9525a9cf46000ull, 0x3d3297137d9f158full, 0x0000000000000000ull, 0x3ff3800000000000ull, 0xbfc9525a9cf46000ull,
  0x3d3297137d9f158full, 0x0000000000000000ull, 0x3ff3400000000000ull, 0xbfc7ab890210e000ull, 0x3d2bdb9072534a58ull,
  0x0000000000000000ull, 0x3ff3000000000000ull, 0xbfc5ff3070a7a000ull, 0x3d38586f183bebf2ull, 0x0000000000000000ull,
  0x3ff3000000000000ull, 0xbfc5ff3070a7a000ull, 0x3d38586f183bebf2ull, 0x0000000000000000ull, 0x3ff2c00000000000ull,
  0xbfc44d2b6ccb8000ull, 0x3d170cc16135783cull, 0x0000000000000000ull, 0x3ff2800000000000ull, 0xbfc29552f8200000ull,
  0x3d35b967f4471dfcull, 0x0000000000000000ull, 0x3ff2400000000000ull, 0xbfc0d77e7cd08000ull, 0xbd3cb2cd2ee2f482ull,
  0x0000000000000000ull, 0x3ff2400000000000ull, 0xbfc0d77e7cd08000ull, 0xbd3cb2cd2ee2f482ull, 0x0000000000000000ull,
  0x3ff2000000000000ull, 0xbfbe27076e2b0000ull, 0x3d2a342c2af0003cull, 0x0000000000000000ull, 0x3ff2000000000000ull,
  0xbfbe27076e2b0000ull, 0x3d2a342c2af0003cull, 0x0000000000000000ull, 0x3ff1c00000000000ull, 0xbfba926d3a4ac000ull,
  0xbd3563650bd22a9cull, 0x0000000000000000ull, 0x3ff1800000000000ull, 0xbfb6f0d28ae58000ull, 0x3d34b4641b664613ull,
  0x0000000000000000ull, 0x3ff1800000000000ull, 0xbfb6f0d28ae58000ull, 0x3d34b4641b664613ull, 0x0000000000000000ull,
  0x3ff1400000000000ull, 0xbfb341d7961bc000ull, 0xbd31d09299837610ull, 0x0000000000000000ull, 0x3ff1400000000000ull,
  0xbfb341d7961bc000ull, 0xbd31d09299837610ull, 0x0000000000000000ull, 0x3ff1000000000000ull, 0xbfaf0a30c0118000ull,
  0x3d2d599e83368e91ull, 0x0000000000000000ull, 0x3ff0c00000000000ull, 0xbfa77458f6330000ull, 0x3d3181dce586af09ull,
  0x0000000000000000ull, 0x3ff0c00000000000ull, 0xbfa77458f6330000ull, 0x3d3181dce586af09ull, 0x0000000000000000ull,
  0x3ff0800000000000ull, 0xbf9f829b0e780000ull, 0xbd2980267c7e09e4ull, 0x0000000000000000ull, 0x3ff0800000000000ull,
  0xbf9f829b0e780000ull, 0xbd2980267c7e09e4ull, 0x0000000000000000ull, 0x3ff0400000000000ull, 0xbf8fc0a8b0fc0000ull,
  0xbcdf1e7cf6d3a69cull, 0x0000000000000000ull, 0x3ff0400000000000ull, 0xbf8fc0a8b0fc0000ull, 0xbcdf1e7cf6d3a69cull,
  0x0000000000000000ull, 0x3ff0000000000000ull, 0x0000000000000000ull, 0x0000000000000000ull, 0x0000000000000000ull,
  0x3ff0000000000000ull, 0x0000000000000000ull, 0x0000000000000000ull, 0x0000000000000000ull, 0x3fef400000000000ull,
  0x3f98492528c90000ull, 0xbd2aa0ba325a0c34ull, 0x0000000000000000ull, 0x3feec00000000000ull, 0x3fa466aed42e0000ull,
  0xbd2c167375bdfd28ull, 0x0000000000000000ull, 0x3fee400000000000ull, 0x3faccb73cddd8000ull, 0x3d3965c36e09f5feull,
  0x0000000000000000ull, 0x3fee000000000000ull, 0x3fb08598b59e4000ull, 0xbd17e5dd7009902cull, 0x0000000000000000ull,
  0x3fed800000000000ull, 0x3fb4d3115d208000ull, 0xbcf53a2582f4e1efull, 0x0000000000000000ull, 0x3fed000000000000ull,
  0x3fb9335e5d594000ull, 0x3d23115c3abd47daull, 0x0000000000000000ull, 0x3fecc00000000000ull, 0x3fbb6ac88dad4000ull,
  0x3d3b1bdff50225c7ull, 0x0000000000000000ull, 0x3fec400000000000ull, 0x3fbfe89139dbc000ull, 0x3d356594d82f7a82ull,
  0x0000000000000000ull, 0x3febc00000000000ull, 0x3fc23d712a49c000ull, 0x3d100d238fd3df5cull, 0x0000000000000000ull,
  0x3feb800000000000ull, 0x3fc365fcb015a000ull, 0xbd3fd3a0afb9691bull, 0x0000000000000000ull, 0x3feb400000000000ull,
  0x3fc4913d8333c000ull, 0xbd353e43558124c4ull, 0x0000000000000000ull, 0x3feac00000000000ull, 0x3fc6f0128b756000ull,
  0x3d3577390d31ef0full, 0x0000000000000000ull, 0x3fea800000000000ull, 0x3fc823c16551a000ull, 0x3d1e0ddb9a631e83ull,
  0x0000000000000000ull, 0x3fea000000000000ull, 0x3fca93ed3c8ae000ull, 0xbd28724350562169ull, 0x0000000000000000ull,
  0x3fe9c00000000000ull, 0x3fcbd087383be000ull, 0xbd2d4bc4595412b6ull, 0x0000000000000000ull, 0x3fe9800000000000ull,
  0x3fcd1037f2656000ull, 0xbd084a7e75b6f6e4ull, 0x0000000000000000ull, 0x3fe9400000000000ull, 0x3fce530effe72000ull,
  0xbd3fdbdbb13f7c18ull, 0x0000000000000000ull, 0x3fe8c00000000000ull, 0x3fd07138604d6000ull, 0xbd3e76324e912b17ull,
  0x0000000000000000ull, 0x3fe8800000000000ull, 0x3fd1178e8227e000ull, 0x3d31ef78ce2d07f2ull, 0x0000000000000000ull,
  0x3fe8400000000000ull, 0x3fd1bf99635a7000ull, 0xbd31ac89575c2125ull, 0x0000000000000000ull, 0x3fe8000000000000ull,
  0x3fd269621134e000ull, 0xbd31b61f10522625ull, 0x0000000000000000ull, 0x3fe7c00000000000ull, 0x3fd314f1e1d36000ull,
  0xbd28e27ad3213cb8ull, 0x0000000000000000ull, 0x3fe7800000000000ull, 0x3fd3c25277333000ull, 0x3d183b54b606bd5cull,
  0x0000000000000000ull,
};
