(** Ordered list equality and structure projection spines under annotated
    fvar renaming. All recursive comparison inputs are derived as frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreReduction SourceFrame SourceSpines
  SourceShift SourceShiftCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftLists.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Lemma head_frame:forall d e,Frame d e ->Frame d(getAppFn e).
Proof. intros;pose proof(proj1(SourceSpines.frame(getAppArgs e)d(getAppFn e)))as hf;rewrite mkAppN_getApp in hf;exact(proj1(hf H)). Qed.
Lemma args_frame:forall d e,Frame d e ->Forall(Frame d)(getAppArgs e).
Proof. intros;pose proof(proj1(SourceSpines.frame(getAppArgs e)d(getAppFn e)))as hf;rewrite mkAppN_getApp in hf;exact(proj2(hf H)). Qed.
Theorem comparison:forall env r,Shift env r ->forall xs ys p d,p<=d ->Forall(Frame d)xs ->Forall(Frame d)ys ->
  IotaExecution.defEqList(CoreReduction.checkerOps r)env(S d)(map(shift p)xs)(map(shift p)ys)=
  IotaExecution.defEqList(CoreReduction.checkerOps r)env d xs ys.
Proof.
  intros env r h;induction xs as[|x xs ih];intros[|y ys]p d hpd hx hy;try reflexivity.
  inversion hx as[|x0 xs0 hfx hxs];inversion hy as[|y0 ys0 hfy hys];subst;cbn[map IotaExecution.defEqList CoreReduction.checkerOps opDefEq].
  rewrite(equal_shift env r h p d x y hpd hfx hfy);apply bind_equal;intros b hb;destruct b;[apply ih;assumption|reflexivity].
Qed.
Lemma projections:forall n p T b,MajorPreparation.etaProjs T(shift p b)n=map(shift p)(MajorPreparation.etaProjs T b n).
Proof. intros;unfold MajorPreparation.etaProjs;rewrite map_map;apply map_ext;intro i;reflexivity. Qed.
Lemma projection_frames:forall d T b n,Frame d b ->Forall(Frame d)(MajorPreparation.etaProjs T b n).
Proof. intros;unfold MajorPreparation.etaProjs;apply Forall_map,Forall_forall;intros;exact H. Qed.
Lemma first_frames:forall d xs n,Forall(Frame d)xs ->Forall(Frame d)(firstn n xs).
Proof. intros d xs n;revert xs;induction n;intros[|x xs]h;cbn[firstn];try constructor;inversion h;subst;auto. Qed.
Lemma skip_frames:forall d xs n,Forall(Frame d)xs ->Forall(Frame d)(skipn n xs).
Proof. intros d xs n;revert xs;induction n;intros[|x xs]h;cbn[skipn];try exact h;try constructor;inversion h;subst;apply IHn;assumption. Qed.
End SourceShiftLists.
Print Assumptions SourceShiftLists.comparison.
