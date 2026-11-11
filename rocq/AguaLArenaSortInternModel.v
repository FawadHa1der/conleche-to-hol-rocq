(** The independent finite two-tier intern model uses logical table lengths
    and lookup. Actual source outcomes refine it without memory-index premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable
  AguaLArenaWordFind AguaLArenaWordInternCode AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaSortInternOutcome AguaLArenaWordInternModel.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable AguaLArenaWordFind AguaLArenaWordInternCode
  AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaSortInternOutcome AguaLArenaWordInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternModel.
Definition sortInternModel kind schema key dd (on:bool) (persistent scratch:table word (handle kind) word) :=
  match sortChoice kind on persistent key with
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
Theorem sort_intern_model kind schema col pb sb key dd m on persistent scratch value mf : WordBases schema pb sb ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord m on persistent scratch ->
  SortInternOutcome kind schema col pb sb key dd m on persistent scratch value mf ->
  let '(h,persistent',scratch'):=sortInternModel kind schema key dd on persistent scratch in
  decode value=h /\ WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord mf on persistent' scratch'.
Proof.
  intros [PB SB] Rel Outcome.
  pose proof (proj1 Rel) as [_ [_ [[C0 Rest0] [[C1 Rest1] Layout]]]].
  assert (Count0:count schema m (W 0)=W (Z.of_nat (List.length (nodes persistent)))).
  { rewrite <-C0; symmetry; apply W_U. }
  assert (Count1:count schema m (W 1)=W (Z.of_nat (List.length (nodes scratch)))).
  { rewrite <-C1; symmetry; apply W_U. }
  destruct Outcome as [Hit|[Hit|[Push|Push]]]; unfold sortInternModel.
  - destruct Hit as [i [Value [Found Memory]]]; rewrite Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base schema (W 0) i),<-PB; reflexivity.
  - destruct Hit as [Miss [On [i [Value [Found Memory]]]]]; subst on; rewrite Miss,Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base schema (W 1) i),<-SB; reflexivity.
  - destruct Push as [Miss [On [Value Updated]]]; subst on; rewrite Miss,<-Count0; subst value; split; [|exact Updated].
    rewrite (handle_from_base schema (W 0) (count schema m (W 0))),<-PB; reflexivity.
  - destruct Push as [Miss [On [MissS [Value Updated]]]]; subst on; rewrite Miss,MissS,<-Count1; subst value; split; [|exact Updated].
    rewrite (handle_from_base schema (W 1) (count schema m (W 1))),<-SB; reflexivity.
Qed.
Print Assumptions sort_intern_model.
End AguaLArenaSortInternModel.
