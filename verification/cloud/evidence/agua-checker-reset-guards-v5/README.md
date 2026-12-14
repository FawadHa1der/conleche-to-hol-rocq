# Reset and promotion build through memo preparation

The [build](build.tar.gz) authenticated 733 prior compiles and compiled
30 additional modules. The reset proofs through SelectedArray now compile
in the incremental run. The driver uses Rocq's dependency order. In this
run it reached AguaLArenaNamePromotionMemoCodec before compiling the
remaining reset targets. Those later targets retain diagnostic status only.

At module 764 the successful lookup case had already rewritten the goal
to a reflexive equality. Providing the original lookup equation no longer
matched the goal. The next version uses reflexivity on that branch and
keeps both the handle bound and encoded result equality. No recursive
kernel check ran. The full port remains incomplete.
