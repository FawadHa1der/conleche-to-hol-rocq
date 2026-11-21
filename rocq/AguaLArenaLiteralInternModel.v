(** The independent finite two-tier intern model uses logical table lengths
    and lookup. Actual source outcomes refine it without memory-index premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable
  AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaSchemas AguaLArenaWordInternModel AguaLArenaGrowHash AguaLArenaLiteralInternOutcome.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaTable AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaSchemas AguaLArenaWordInternModel
  AguaLArenaGrowHash AguaLArenaLiteralInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternModel.
Definition literalInternModel key dd (on:bool) (persistent scratch:table literalRawKey(handle ExprKind)word) :=
  match find literalRawEq persistent key with
  | Some h=>(h,persistent,scratch)
  | None=>if on then
      match find literalRawEq scratch key with
      | Some h=>(h,persistent,scratch)
      | None=>let h:=decode (makeHandle(constructorSchema CLit) (W 1) (W (Z.of_nat (List.length (nodes scratch))))) in
          (h,persistent,push literalRawEq scratch key dd h)
      end
    else let h:=decode (makeHandle(constructorSchema CLit) (W 0) (W (Z.of_nat (List.length (nodes persistent))))) in
      (h,push literalRawEq persistent key dd h,scratch)
  end.
Local Opaque U W.
Theorem literal_intern_model pb sb key dd m on persistent scratch value mf : WordBases(constructorSchema CLit) pb sb ->
  LiteralRawStore m on persistent scratch ->
  LiteralInternOutcome pb sb key dd m on persistent scratch value mf ->
  let '(h,persistent',scratch'):=literalInternModel key dd on persistent scratch in
  decode value=h /\ LiteralRawStore mf on persistent' scratch'.
Proof.
  intros [PB SB] Rel Outcome.
  pose proof Rel as [_ [_ [[C0 Rest0] [[C1 Rest1] Layout]]]].
  assert (Count0:count(constructorSchema CLit) m (W 0)=W (Z.of_nat (List.length (nodes persistent)))).
  { rewrite <-C0; symmetry; apply W_U. }
  assert (Count1:count(constructorSchema CLit) m (W 1)=W (Z.of_nat (List.length (nodes scratch)))).
  { rewrite <-C1; symmetry; apply W_U. }
  destruct Outcome as [Hit|[Hit|[Push|Push]]]; unfold literalInternModel.
  - destruct Hit as [i [Value [Found Memory]]]; rewrite Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base(constructorSchema CLit) (W 0) i),<-PB; reflexivity.
  - destruct Hit as [Miss [On [i [Value [Found Memory]]]]]; subst on; rewrite Miss,Found; subst value mf; split; [|exact Rel].
    rewrite (handle_from_base(constructorSchema CLit) (W 1) i),<-SB; reflexivity.
  - destruct Push as [Miss [On [Value Updated]]]; subst on; rewrite Miss,<-Count0; subst value; split; [|exact Updated].
    rewrite (handle_from_base(constructorSchema CLit) (W 0) (count(constructorSchema CLit) m (W 0))),<-PB; reflexivity.
  - destruct Push as [Miss [On [MissS [Value Updated]]]]; subst on; rewrite Miss,MissS,<-Count1; subst value; split; [|exact Updated].
    rewrite (handle_from_base(constructorSchema CLit) (W 1) (count(constructorSchema CLit) m (W 1))),<-SB; reflexivity.
Qed.
Print Assumptions literal_intern_model.
End AguaLArenaLiteralInternModel.
