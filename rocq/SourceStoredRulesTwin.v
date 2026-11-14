(** Exact constructed recursor metadata and outside seed lists at
    pointwise equal reads, without equality of lookup function values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity BlockRecursor BlockRecCheck BlockLookupCongruence
 SourceNestContextTwin SourceNestContextReads CachedBlockTail.
Unset Implicit Arguments.
Module SourceStoredRulesTwin.
Import BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Reads.
Variables(f g:Name->option ConstantInfo).
Hypothesis Read:forall n,f n=g n.
Theorem k ctor:recRuleKOf f ctor=recRuleKOf g ctor.
Proof.
 unfold recRuleKOf;rewrite Read;destruct(g ctor)as[ci|];[destruct ci|];try reflexivity.
 match goal with|-context[getAppFn ?e]=>destruct(getAppFn e)end;try reflexivity;rewrite Read;reflexivity.
Qed.
Theorem eta ctor:recRuleEtaOf f ctor=recRuleEtaOf g ctor.
Proof.
 unfold recRuleEtaOf;rewrite Read;destruct(g ctor)as[ci|];[destruct ci|];try reflexivity.
 match goal with|-context[getAppFn ?e]=>destruct(getAppFn e)end;try reflexivity;rewrite Read;reflexivity.
Qed.
Theorem rules np cs:forall rhss,sumRules f np cs rhss=sumRules g np cs rhss.
Proof.
 induction cs as[|[cv nf]cs IH];intros[|rhs rhss];try reflexivity.
 cbn[sumRules];rewrite k,eta,IH;reflexivity.
Qed.
Theorem stored cv rp m rhss:tgtStoredRules f cv rp m rhss=tgtStoredRules g cv rp m rhss.
Proof. unfold tgtStoredRules;rewrite rules;reflexivity. Qed.
Theorem records p out:forall i,CachedBlockTail.blockRecInfos f p i out=CachedBlockTail.blockRecInfos g p i out.
Proof.
 induction out as[|[cv[m rhss]]out IH];intro i;[reflexivity|].
 cbn[CachedBlockTail.blockRecInfos];rewrite stored,IH;reflexivity.
Qed.
End Reads.
Theorem seeds a b holes ms:SourceNestContextTwin.Equal a b->classSeeds a holes ms=classSeeds b holes ms.
Proof.
 intro Ctx;unfold classSeeds;apply BlockLookupCongruence.filter_map;intro m.
 destruct(majorMember m);[reflexivity|rewrite(SourceNestContextReads.seed a b Ctx);reflexivity].
Qed.
End SourceStoredRulesTwin.
Print Assumptions SourceStoredRulesTwin.records.
Print Assumptions SourceStoredRulesTwin.seeds.
