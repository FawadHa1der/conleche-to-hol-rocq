(** Successful concrete stores of an ordered pin vector. Each write carries
    its actual bounds guard; addresses retain the original fixed offsets. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory AguaLHoistFrame.
Import ListNotations X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLPinVectorWrites.
Definition address base offset:=match offset with
 |Datatypes.O=>base|Datatypes.S _=>add base(W(Z.of_nat offset))end.
Inductive Writes base: nat->list word->mem->mem->Prop:=
 |done offset m:Writes base offset[]m m
 |put offset value values before after:
  bound(address base offset)(words before(tier0 200))=true->
  Writes base(Datatypes.S offset)values(set64 before(tier0 200)(address base offset)value)after->
  Writes base offset(value::values)before after.
Fixpoint writePins before base offset values:=match values with
 |[]=>before
 |value::rest=>writePins(set64 before(tier0 200)(address base offset)value)base(Datatypes.S offset)rest end.
Theorem exact_memory base offset values before after:
 Writes base offset values before after->after=writePins before base offset values.
Proof. intro Run;induction Run;cbn[writePins];[reflexivity|exact IHRun]. Qed.
Theorem frame base offset values before after:
 Writes base offset values before after->HoistFrame before after.
Proof.
 intro Run;induction Run as[offset m|offset value values before after Bound Tail IH];[apply AguaLHoistFrame.refl|].
 eapply AguaLHoistFrame.trans.
 - exact(AguaLHoistFrame.array_write before 200 (address base offset)value ltac:(lia)).
 - exact IH.
Qed.
Theorem other base offset values before after a:
 Writes base offset values before after->a<>tier0 200->words after a=words before a.
Proof.
 intros Run Other;induction Run;[reflexivity|].
 rewrite IHRun,words_set64_other by exact Other;reflexivity.
Qed.
Theorem bytes_unchanged base offset values before after a:
 Writes base offset values before after->bytes after a=bytes before a.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;reflexivity]. Qed.
End AguaLPinVectorWrites.
Print Assumptions AguaLPinVectorWrites.exact_memory.
Print Assumptions AguaLPinVectorWrites.frame.
