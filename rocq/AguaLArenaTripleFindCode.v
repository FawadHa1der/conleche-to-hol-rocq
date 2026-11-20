(** Actual let/projection fingerprint finders: a hash filter followed by
    three concrete field comparisons, with the pinned register renaming. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTripleExprLayout.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTripleExprLayout.
Unset Implicit Arguments.
Module AguaLArenaTripleFindCode.
Definition tripleRecordArray kind:=recordArray(constructorSchema(tripleExprConstructor kind)).
Definition tripleSlotArray kind:=slotArray(constructorSchema(tripleExprConstructor kind)).
Definition tripleFindPacked kind:=Ld64T(tripleRecordArray kind)(Var 0)(Binary BMul(Binary BSub(Var 5)(Const(W 1)))(Const(W 2))).
Definition tripleFindWide kind:=Ld64T(tripleRecordArray kind)(Var 0)(Binary BAdd(Binary BMul(Binary BSub(Var 5)(Const(W 1)))(Const(W 2)))(Const(W 1))).
Definition tripleFindLow kind:=Binary BAnd(tripleFindPacked kind)(Const(W 4294967295)).
Definition tripleFindHigh kind:=Binary BShr(tripleFindPacked kind)(Const(W 32)).
Definition tripleFindMatch kind:=CAnd(Compare Eq(tripleFindLow kind)(Var 10))
 (CAnd(Compare Eq(match kind with TLet=>tripleFindHigh kind|TProj=>tripleFindWide kind end)(Var 11))
 (Compare Eq(match kind with TLet=>tripleFindWide kind|TProj=>tripleFindHigh kind end)(Var 12))).
Definition tripleFindStep kind:=Seq(findLoad(tripleSlotArray kind))
 (Seq(Ite(findKey(tripleSlotArray kind))(Ite(tripleFindMatch kind)findHit Skip)Skip)findAdvance).
Definition tripleFindLoop kind:=While(Compare Ult(Var 4)(Var 2))(tripleFindStep kind).
Definition tripleFindCanonical kind:=Seq(findHead(tripleSlotArray kind))
 (Seq(Assign 7(Var 1))(Seq(tripleFindLoop kind)(Stop(Const(W 0))))).
Definition tripleFindVar(x:nat):nat:=if Nat.eqb x 0 then 0 else if Nat.ltb x 10 then(x+3)%nat
 else if Nat.eqb x 10 then 1 else if Nat.eqb x 11 then 2 else if Nat.eqb x 12 then 3 else x.
Theorem triple_find_var_injective:Injective tripleFindVar.
Proof.
 intros x y E;unfold tripleFindVar in E.
 repeat match type of E with
 |context[if Nat.eqb ?a ?b then _ else _]=>destruct(Nat.eqb a b)eqn:?;try discriminate
 |context[if Nat.ltb ?a ?b then _ else _]=>destruct(Nat.ltb a b)eqn:?;try discriminate
 end;
 repeat match goal with
 |H:Nat.eqb _ _=true|-_=>apply Nat.eqb_eq in H
 |H:Nat.eqb _ _=false|-_=>apply Nat.eqb_neq in H
 |H:Nat.ltb _ _=true|-_=>apply Nat.ltb_lt in H
 |H:Nat.ltb _ _=false|-_=>apply Nat.ltb_ge in H
 end;lia.
Qed.
Definition exactTripleFind kind:=FunDecl 5 13(mapS tripleFindVar(tripleFindCanonical kind)).
End AguaLArenaTripleFindCode.
Print Assumptions AguaLArenaTripleFindCode.triple_find_var_injective.
