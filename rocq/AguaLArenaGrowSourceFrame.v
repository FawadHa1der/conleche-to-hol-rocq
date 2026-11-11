(** Exact source write footprints show that renaming a growth block past
    the push parameters preserves those caller locals, including its result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLMapSource AguaLArenaFindRenaming.
Import ListNotations AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLMapSource AguaLArenaFindRenaming.
Unset Implicit Arguments.
Module AguaLArenaGrowSourceFrame.
Theorem writes_renamed f c : writes (mapS f c)=List.map f (writes c).
Proof. induction c; cbn [mapS writes]; try reflexivity; rewrite ?IHc,?IHc1,?IHc2,?map_app; reflexivity. Qed.
Theorem shifted_write_gap shift c j : (0<j<=shift)%nat -> ~In j (writes (mapS (lvF shift) c)).
Proof.
  intros Gap Member; rewrite writes_renamed in Member; apply in_map_iff in Member as [x [Same Inside]].
  unfold lvF in Same; destruct x; cbn in Same; lia.
Qed.
Theorem renamed_gap_frame p fuel shift c s r t j : (0<j<=shift)%nat ->
  step p (exec p fuel) (mapS (lvF shift) c) s=Ok (r,t) -> locals t j=locals s j.
Proof.
  intros Gap Run; exact (post_locals (@fsound_stepExec p fuel _ _ empty _ _ Run (holds_empty s)) j
    (shifted_write_gap shift c j Gap)).
Qed.
Print Assumptions renamed_gap_frame.
End AguaLArenaGrowSourceFrame.
