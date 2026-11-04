(** The actual recursor-generation guard enforces singleton/non-nested
    shape whenever large elimination is requested at a zero payload
    universe. This is evaluated at an arbitrary universe assignment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module LargeEliminationGuard.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma allowed:forall p nested phi,blockLargeElimAllowed p nested=true->
  Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  InductiveBlocks.bs_large p=true /\ InductiveBlocks.blockK p=1 /\ nested=false /\ InductiveBlocks.numCtors p<=1.
Proof.
  intros p nested phi ha hz;unfold blockLargeElimAllowed in ha;apply orb_true_iff in ha as[hn|hs].
  - exfalso;exact(UniverseCompare.isNeverZero_sound _ hn phi hz).
  - apply andb_true_iff in hs as[hs hc];apply andb_true_iff in hs as[hs hnest];apply andb_true_iff in hs as[hl hk].
    apply Nat.eqb_eq in hk;apply negb_true_iff in hnest;apply orb_true_iff in hc as[hc|hc];apply Nat.eqb_eq in hc;repeat split;auto;lia.
Qed.
Theorem generated:forall ops env p nested params tbl rd ms cvs block out,
  genRecCheck ops env p nested params tbl rd ms cvs block=ret out->
  InductiveBlocks.bs_large p=true->forall phi,Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  InductiveBlocks.blockK p=1 /\ nested=false /\
  Forall(fun m=>exists i,majorMember m=Some i)ms /\ InductiveBlocks.numCtors p<=1.
Proof.
  intros ops env p nested params tbl rd ms cvs block out hr hl phi hz;unfold genRecCheck in hr.
  apply bind_ok in hr as[[][hp hr]];apply bind_ok in hr as[stream[hstream hr]];
    apply bind_ok in hr as[[][hk hr]];apply bind_ok in hr as[[][hg hr]].
  apply guard_ok in hg as[hg _];rewrite hl in hg;cbn[andb]in hg;rewrite negb_involutive in hg.
  destruct(allowed p _ phi hg hz)as[_[hk'[hn hc]]];apply orb_false_iff in hn as[hn ha].
  split;[exact hk'|split;[exact hn|split;[|exact hc]]].
  apply Forall_forall;intros m hm;assert(hm':negb(isSome(majorMember m))=false).
  { destruct(negb(isSome(majorMember m)))eqn:he;[|reflexivity].
    assert(hex:existsb(fun m=>negb(isSome(majorMember m)))ms=true)by(apply existsb_exists;exists m;auto);congruence. }
  destruct(majorMember m)as[i|]eqn:hi;[exists i;reflexivity|discriminate].
Qed.
Lemma member_count:forall ms m,In m ms->length(InductiveBlocks.ms_ctors m)<=InductiveBlocks.numCtorsOf ms.
Proof.
  induction ms;intros m hm;[contradiction|destruct hm as[<-|hm];cbn[InductiveBlocks.numCtorsOf];[lia|pose proof(IHms m hm);lia]].
Qed.
Theorem generated_member:forall ops env p nested params tbl rd ms cvs block out,
  genRecCheck ops env p nested params tbl rd ms cvs block=ret out->
  InductiveBlocks.bs_large p=true->forall phi,Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  forall m,In m(InductiveBlocks.bs_members p)->length(InductiveBlocks.ms_ctors m)<=1.
Proof.
  intros ops env p nested params tbl rd ms cvs block out hr hl phi hz m hm.
  pose proof(proj2(proj2(proj2(generated _ _ _ _ _ _ _ _ _ _ _ hr hl phi hz))))as hc.
  pose proof(member_count _ _ hm);unfold InductiveBlocks.numCtors in hc;lia.
Qed.
End LargeEliminationGuard.
Print Assumptions LargeEliminationGuard.generated.
