/* LD_PRELOAD shim: fesetround does nothing and reports success (a rounding mode that is silently ignored) */
int fesetround(int m){ (void)m; return 0; }
