(** The assembly-layout boundary used by the compiler and ABI proofs.
    Instruction positions are not byte addresses. The Host laws connect
    labels, decoded instructions and their actual successor byte addresses.
    They are layout laws, not a program-refinement or verdict assumption. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse.
Import ListNotations X64Words X64 X64Parse.
Set Implicit Arguments.
Module X64Layout.

Record Host (program : list directive) := MakeHost {
  hostExecutable : executable;
  addrOf : nat -> word;
  instructionAt : forall k i, nth_error program k = Some (Instruction i) ->
    fetch hostExecutable (addrOf k) = Some (i,addrOf (Datatypes.S k));
  labelAt : forall k l, nth_error program k = Some (Label l) ->
    labels hostExecutable l = addrOf k;
  labelSizeZero : forall k l, nth_error program k = Some (Label l) ->
    addrOf (Datatypes.S k) = addrOf k
}.
Definition Segment (program : list directive) (k : nat) (block : list directive) :=
  forall j d, nth_error block j = Some d -> nth_error program (k+j) = Some d.
Definition Contains (block program : list directive) :=
  exists pre post, program = (pre ++ block ++ post)%list.
Lemma contains_segment block program : Contains block program ->
  exists k, Segment program k block.
Proof.
  intros [pre [post E]]. subst program. exists (List.length pre). intros j d H.
  rewrite nth_error_app2 by lia. replace (List.length pre+j-List.length pre) with j by lia.
  rewrite nth_error_app1; [exact H|apply nth_error_Some; rewrite H; discriminate].
Qed.
Lemma segment_head program k d ds : Segment program k (d::ds) -> nth_error program k = Some d.
Proof. intro H; specialize (H 0 d eq_refl); now rewrite Nat.add_0_r in H. Qed.
Lemma segment_tail program k d ds : Segment program k (d::ds) -> Segment program (Datatypes.S k) ds.
Proof.
  intros H j x E. specialize (H (Datatypes.S j) x E).
  replace (k + Datatypes.S j) with (Datatypes.S k+j) in H by lia; exact H.
Qed.
Lemma segment_instruction program (h : Host program) k i ds :
  Segment program k (Instruction i :: ds) ->
  fetch (hostExecutable h) (addrOf h k) = Some (i,addrOf h (Datatypes.S k)).
Proof. intro H; apply instructionAt; eapply segment_head; eauto. Qed.
Lemma segment_label program (h : Host program) k l ds :
  Segment program k (Label l :: ds) -> labels (hostExecutable h) l = addrOf h (Datatypes.S k).
Proof.
  intro H. pose proof (segment_head H) as E.
  rewrite (@labelAt program h k l E). symmetry; exact (@labelSizeZero program h k l E).
Qed.
Lemma firstn_skipn_contains A n k (xs block : list A) :
  firstn n (skipn k xs) = block -> exists pre post, xs = (pre ++ block ++ post)%list.
Proof.
  intro H. exists (firstn k xs),(skipn n (skipn k xs)). rewrite <-H,firstn_skipn,firstn_skipn; reflexivity.
Qed.
Lemma chunk_contains c cs block : In c cs -> Contains block (code (chunkFile c)) ->
  Contains block (code (joinsFile cs)).
Proof.
  intros H [pre [post E]]. induction cs as [|a cs IH]; [contradiction|].
  destruct H as [H|H].
  - subst a. exists pre,(post ++ code (joinsFile cs))%list.
    cbn [joinsFile appendFile code]. rewrite E. now rewrite !app_assoc.
  - specialize (IH H). destruct IH as [p [q K]].
    exists (code (chunkFile a) ++ p)%list,q.
    cbn [joinsFile appendFile code]. rewrite K. now rewrite !app_assoc.
Qed.
End X64Layout.
