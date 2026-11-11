(** The independent finite two-tier intern model uses logical table lengths
    and lookup. Actual source outcomes refine it without memory-index premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable
  AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaWordInternOutcome.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable AguaLArenaWordAppend
  AguaLArenaGrowHash AguaLArenaWordInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternModel.
Definition WordBases schema pb sb := pb=makeHandle schema (W 0) (W 0) /\ sb=makeHandle schema (W 1) (W 0).
Theorem handle_from_base schema tier i : makeHandle schema tier i=add (makeHandle schema tier (W 0)) i.
Proof. unfold makeHandle; destruct (wideRecords schema); unfold wideWord,narrowWord; rewrite add_zero; reflexivity. Qed.
Definition wordInternModel D kind schema key dd (on:bool) (persistent scratch:table word (handle kind) D) :=
  match find eqb persistent key with
  | Some h=>(h,persistent,scratch)
  | None=>if on then
      match find eqb scratch key with
      | Some h=>(h,persistent,scratch)
      | None=>let h:=decode (makeHandle schema (W 1) (W (Z.of_nat (List.length (nodes scratch))))) in
          (h,persistent,push eqb scratch key dd h)
      end
    else let h:=decode (makeHandle schema (W 0) (W (Z.of_nat (List.length (nodes persistent))))) in
      (h,push eqb persistent key dd h,scratch)
  end.
Local Opaque U W.
Theorem word_intern_model D kind schema pb sb key dd m on persistent scratch value mf : WordBases schema pb sb ->
  WordStore D kind schema fnvWord m on persistent scratch ->
  WordInternOutcome D kind schema pb sb key dd m on persistent scratch value mf ->
  let '(h,persistent',scratch'):=wordInternModel D kind schema key dd on persistent scratch in
  decode value=h /\ WordStore D kind schema fnvWord mf on persistent' scratch'.
Proof.
  intros [PB SB] Rel Outcome.
  pose proof Rel as [_ [_ [[C0 Rest0] [[C1 Rest1] Layout]]]].
  assert (Count0:count schema m (W 0)=W (Z.of_nat (List.length (nodes persistent)))).
  { rewrite <-C0; symmetry; apply W_U. }
  assert (Count1:count schema m (W 1)=W (Z.of_nat (List.length (nodes scratch)))).
  { rewrite <-C1; symmetry; apply W_U. }
  destruct Outcome as [Hit|[Hit|[Push|Push]]]; unfold wordInternModel.
  - destruct Hit as [i [Value [Found Memory]]]; rewrite Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base schema (W 0) i),<-PB; reflexivity.
  - destruct Hit as [Miss [On [i [Value [Found Memory]]]]]; subst on; rewrite Miss,Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base schema (W 1) i),<-SB; reflexivity.
  - destruct Push as [Miss [On [Value Updated]]]; subst on; rewrite Miss,<-Count0; subst value; split; [|exact Updated].
    rewrite (handle_from_base schema (W 0) (count schema m (W 0))),<-PB; reflexivity.
  - destruct Push as [Miss [On [MissS [Value Updated]]]]; subst on; rewrite Miss,MissS,<-Count1; subst value; split; [|exact Updated].
    rewrite (handle_from_base schema (W 1) (count schema m (W 1))),<-SB; reflexivity.
Qed.
Print Assumptions word_intern_model.
End AguaLArenaWordInternModel.
