(** The actual map's getter branch exposes exactly one decoded handle and
    leaves memory intact. The concrete name/expression contracts are supplied
    by their already-proved original getter implementations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveMapCode.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveMapCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapGetter.
Definition MapGetterCorrect{A}p expressions(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):=
 forall fuel s id index returned final,Inv(heap s)->NaturalValue id index->
 invoke p(exec p fuel)(viMapGetter expressions)[id]s=Ok(returned,final)->
 final=s/\exists handle value,returned=[handle]/\decode index=Some value/\Meaning(heap s)handle value.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem map_getter{A}p expressions Inv decode Meaning:
 @MapGetterCorrect A p expressions Inv decode Meaning->forall fuel s index signal final,
 Inv(heap s)->locals s 4=viMapKind expressions->
 NaturalValue(readWord(heap s)(tier0 70)(add(add(locals s 0)(mul(locals s 2)(locals s 5)))(locals s 3)))index->
 step p(exec p fuel)viMapGet s=Ok(signal,final)->
 exists handle value,signal=Normal/\final=setLoc s 6 handle/\decode index=Some value/\Meaning(heap s)handle value.
Proof.
 intros Getter fuel s index signal final Invariant Kind Natural Run.
 unfold viMapGet in Run;cbn[step evalC evalCmp evalE bind]in Run;rewrite Kind in Run.
 destruct expressions;cbn[viMapKind]in Run.
 all:try(change(eqb(W 1)(W 0))with false in Run);try rewrite X64Words.eqb_refl in Run.
 all:cbn[bind step evalArgs evalE evalBin viMapCell]in Run.
 all:destruct(ld64(heap s)(tier0 70)(add(add(locals s 0)(mul(locals s 2)(locals s 5)))(locals s 3)))as[id|error]eqn:Read;
 cbn[bind]in Run;[|discriminate].
 all:pose proof(front_id_ld64 _ _ _ _ Read)as Value;subst id.
 all:match type of Run with context[invoke ?program ?continuation ?name ?args ?state]=>
 destruct(invoke program continuation name args state)as[[values after]|error]eqn:Call end;cbn[bind]in Run;[|discriminate].
 all:destruct(Getter fuel s _ index values after Invariant Natural Call)as[After[handle[value[Values[Decode HasMeaning]]]]];subst after values.
 all:cbn[setLocs hd tl]in Run;injection Run as Signal Last;subst signal final;exists handle,value;split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.
End AguaLFrontInductiveMapGetter.
Print Assumptions AguaLFrontInductiveMapGetter.map_getter.
