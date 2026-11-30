(** The three literal table traversals receive the original source pointers and
    counts, with exact destination offsets. Caller-local restoration is derived
    from each actual invocation, including arbitrary returned temporary values. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallBlockCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallBlockCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallTableCalls.
Local Opaque exec invoke U W add.
Theorem install_tables_calls p fuel s signal final:
 step p(exec p fuel)installIndTypes s=Ok(signal,final)->
 exists typeValues typed ctorValues ctored recValues reced,
 invoke p(exec p fuel)"inst_types"[locals s 7;locals s 0;locals s 1;W 0]s=Ok(typeValues,typed)/\
 invoke p(exec p fuel)"inst_ctors"[add(locals s 7)(locals s 1);locals s 2;locals s 3;W 0](setLocs typed[8%nat]typeValues)=Ok(ctorValues,ctored)/\
 invoke p(exec p fuel)"inst_recs"[add(add(locals s 7)(locals s 1))(locals s 3);locals s 4;locals s 5;W 0](setLocs ctored[8%nat]ctorValues)=Ok(recValues,reced)/\
 step p(exec p fuel)installIndPush(setLocs reced[8%nat]recValues)=Ok(signal,final)/\
 (forall index,(index<8)%nat->locals(setLocs reced[8%nat]recValues)index=locals s index).
Proof.
 intro Run;destruct(install_block_types p(exec p fuel)s signal final Run)as(typeValues&typed&Types&Tail1).
 pose proof(@invoke_locals _ _ _ _ _ _ _ Types)as TypedLocals.
 destruct(install_block_ctors p(exec p fuel)(setLocs typed[8%nat]typeValues)signal final Tail1)as(ctorValues&ctored&Ctors&Tail2).
 assert(CtorArgs:[add(locals(setLocs typed[8%nat]typeValues)7)(locals(setLocs typed[8%nat]typeValues)1);locals(setLocs typed[8%nat]typeValues)2;locals(setLocs typed[8%nat]typeValues)3;W 0]=
 [add(locals s 7)(locals s 1);locals s 2;locals s 3;W 0]).
 { cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite TypedLocals;reflexivity. }
 rewrite CtorArgs in Ctors;pose proof(@invoke_locals _ _ _ _ _ _ _ Ctors)as CtoredLocals.
 destruct(install_block_recs p(exec p fuel)(setLocs ctored[8%nat]ctorValues)signal final Tail2)as(recValues&reced&Recs&Tail3).
 assert(RecArgs:[add(add(locals(setLocs ctored[8%nat]ctorValues)7)(locals(setLocs ctored[8%nat]ctorValues)1))(locals(setLocs ctored[8%nat]ctorValues)3);locals(setLocs ctored[8%nat]ctorValues)4;locals(setLocs ctored[8%nat]ctorValues)5;W 0]=
 [add(add(locals s 7)(locals s 1))(locals s 3);locals s 4;locals s 5;W 0]).
 { cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite CtoredLocals;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite TypedLocals;reflexivity. }
 rewrite RecArgs in Recs;pose proof(@invoke_locals _ _ _ _ _ _ _ Recs)as RecedLocals.
 exists typeValues,typed,ctorValues,ctored,recValues,reced;split;[exact Types|split;[exact Ctors|split;[exact Recs|split;[exact Tail3|]]]].
 intros index Bound;assert(Different:Nat.eqb index 8=false)by(apply Nat.eqb_neq;lia).
 cbn[setLocs setLoc hd tl locals];rewrite Different,RecedLocals;cbn[setLocs setLoc hd tl locals];rewrite Different,CtoredLocals;cbn[setLocs setLoc hd tl locals];rewrite Different,TypedLocals;reflexivity.
Qed.
End AguaLFrontInductiveInstallTableCalls.
Print Assumptions AguaLFrontInductiveInstallTableCalls.install_tables_calls.
