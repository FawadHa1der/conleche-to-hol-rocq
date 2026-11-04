(** Canonical syntactic telescope opening supplies each constructor field
    annotation at its own query depth, without any semantic assumptions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceFrame SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFieldFrames.
Import BlockInstallation SourceFrame.
Definition Fields off fvs:=forall j fv,nth_error fvs j=Some fv->Frame(off+j)(fvarTypeD fv).
Theorem opened:forall n d e fvs tail,Frame d e->openPisAtFvars n e d=Some(fvs,tail)->Fields d fvs/\Frame(d+n)tail.
Proof.
  intro n;induction n as[|n ih];intros d e fvs tail hf hr.
  - cbn[openPisAtFvars]in hr;inversion hr;subst;split;[intros[|j]fv h;discriminate|rewrite Nat.add_0_r;exact hf].
  - destruct e;cbn[openPisAtFvars]in hr;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs rest]|]eqn:ho;try discriminate.
    inversion hr;subst fvs tail;apply SourceReduction.frame_pi in hf as[ha[hw[hb hl]]].
    destruct(ih(S d)(instantiate1 e2(EFVar d e1)0)vs rest(frame_open d e1 e2 ha hw hb hl)ho)as[hvs hrest].
    split;[|replace(d+S n)with(S d+n)by lia;exact hrest].
    intros[|j]fv hfv;cbn[nth_error]in hfv.
    + inversion hfv;subst;cbn[fvarTypeD];rewrite Nat.add_0_r;exact ha.
    + replace(d+S j)with(S d+j)by lia;exact(hvs j fv hfv).
Qed.
Theorem skip:forall off n fvs,Fields off fvs->Fields(off+n)(skipn n fvs).
Proof.
  intros off n fvs hf j fv he;rewrite nth_error_skipn in he.
  replace(off+n+j)with(off+(n+j))by lia;exact(hf(n+j)fv he).
Qed.
End CachedFieldFrames.
Print Assumptions CachedFieldFrames.opened.
