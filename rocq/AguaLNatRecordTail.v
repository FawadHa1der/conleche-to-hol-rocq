(** The two original slice_has calls and final boolean return of nat_op_record.
    Both successful recursive scans use the physical canonical name meanings. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax CoreNative X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLSliceHasTrace AguaLSliceHasMeaning.
Import ListNotations CoreNative X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLSliceHasTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatRecordTail.
Definition tail scanName:=Seq(Call[5%nat]scanName[Var 1;Var 2;Var 0;Const(W 0)])
 (Seq(Call[6%nat]scanName[Var 3;Var 4;Var 0;Const(W 0)])
 (Seq(Ite(COr(Compare Ne(Var 5)(Const(W 0)))(Compare Ne(Var 6)(Const(W 0))))
  (Return[Const(W 1)])Skip)(Return[Const(W 0)]))).
Local Opaque U W add eqb invoke exec.
Theorem execution graph p fuel scanName s name signal final:
 lookup p scanName=Some(exactSlice scanName)->NameStores graph(heap s)->
 AguaLArenaNameGraph.nameScratchOpen graph=false->FrontNameMeaning(heap s)(locals s 0)name->
 NamedVector(heap s)(locals s 1)natDivModNames->U(locals s 2)=8->
 NamedVector(heap s)(locals s 3)natOpNames->U(locals s 4)=7->
 step p(exec p fuel)(tail scanName)s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[if(Syntax.Name_mem name natDivModNames||Syntax.Name_mem name natOpNames)then W 1 else W 0].
Proof.
 intros Lookup Stores Closed Query DivMod DivCount Ops OpCount Run.
 cbn[tail step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)scanName[locals s 1;locals s 2;locals s 0;W 0]s)
  as[[returned middle]|failure]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(AguaLSliceHasMeaning.execution graph p fuel scanName(locals s 1)(locals s 2)(locals s 0)
  s returned middle natDivModNames name Lookup Stores Closed DivMod Query DivCount First)as[Middle Returned].
 subst middle returned.
 cbn[setLocs setLoc evalArgs evalE heap locals hd tl Nat.eqb bind step]in Run.
 match type of Run with
 |context[invoke p(exec p fuel)scanName ?args ?start]=>
  destruct(invoke p(exec p fuel)scanName args start)as[[returned middle]|failure]eqn:Second;
  cbn[bind]in Run;[|discriminate];
  destruct(AguaLSliceHasMeaning.execution graph p fuel scanName(locals s 3)(locals s 4)(locals s 0)
   start returned middle natOpNames name Lookup Stores Closed Ops Query OpCount Second)as[Middle Returned];
  subst middle returned
 end.
 cbn[setLocs setLoc evalArgs evalE evalC evalCmp heap locals hd tl Nat.eqb bind step retVal]in Run.
 assert(One: eqb(W 1)(W 0)=false)by(vm_compute;reflexivity).
 assert(Zero: eqb(W 0)(W 0)=true)by(apply eqb_refl).
 destruct(Syntax.Name_mem name natDivModNames), (Syntax.Name_mem name natOpNames);
  rewrite ?One,?Zero in Run;
  cbn[negb bind step evalArgs evalE retVal orb]in Run;
  injection Run as Signal Final;subst signal final;split;reflexivity.
Qed.
End AguaLNatRecordTail.
Print Assumptions AguaLNatRecordTail.execution.
