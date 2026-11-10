(** Physical caller locals below the inlined callee's offset remain intact;
    the callee's shifted frame and memory evolve together. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLInlineShift.
Import ListNotations X64Words AguaL AguaLInlineShift.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineState.
Definition ShiftFrame o caller s t := Shifted o s t /\ forall x,x<o -> locals t x=locals caller x.
Lemma shifted_set o s t x v : Shifted o s t -> Shifted o (setLoc s x v) (setLoc t (x+o) v).
Proof.
  intros [Heap Loc]; split; [exact Heap|]. intro y; cbn [setLoc locals].
  assert (Eq:Nat.eqb (y+o) (x+o)=Nat.eqb y x).
  { apply Bool.eq_true_iff_eq; rewrite !Nat.eqb_eq; lia. }
  rewrite Eq; destruct (Nat.eqb y x); [reflexivity|apply Loc].
Qed.
Lemma shift_frame_set o caller s t x v : ShiftFrame o caller s t ->
  ShiftFrame o caller (setLoc s x v) (setLoc t (x+o) v).
Proof.
  intros [Rel Frame]; split; [apply shifted_set; exact Rel|].
  intros y Y; cbn [setLoc locals]; assert (E:Nat.eqb y (x+o)=false) by (apply Nat.eqb_neq; lia).
  rewrite E; apply Frame; exact Y.
Qed.
Lemma shift_frame_heap o caller s t m : ShiftFrame o caller s t ->
  ShiftFrame o caller (setHeap s m) (setHeap t m).
Proof. intros [[Heap Loc] Frame]; split; [split; [reflexivity|exact Loc]|exact Frame]. Qed.
Definition ShiftResult {A} o caller (r s:result (A*state)) := match r,s with
| Ok (a,x),Ok (b,y)=>a=b /\ ShiftFrame o caller x y
| Error e,Error f=>e=f|_,_=>False end.
Lemma shift_result_ok A o caller (a:A) s t : ShiftFrame o caller s t -> ShiftResult o caller (Ok (a,s)) (Ok (a,t)).
Proof. intro Rel; split; [reflexivity|exact Rel]. Qed.
Lemma shift_result_bind A B o caller (r s:result (A*state))
    (f g:A->state->result (B*state)) :
  ShiftResult o caller r s ->
  (forall a x y,ShiftFrame o caller x y -> ShiftResult o caller (f a x) (g a y)) ->
  ShiftResult o caller (bind r (fun '(a,x)=>f a x)) (bind s (fun '(a,x)=>g a x)).
Proof.
  destruct r as [[a x]|e],s as [[b y]|f0]; cbn [ShiftResult bind]; try contradiction.
  - intros [-> Rel] H; apply H; exact Rel.
  - intros -> H; reflexivity.
Qed.
Print Assumptions shift_frame_set.
End AguaLInlineState.
