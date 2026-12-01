(** Stored generated-rule metadata reads the historical constructor
    index before any generated recursor is pushed. K and eta probes remain
    distinct actual reads, retaining the source's fallback behavior. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockPositivity BlockRecursor CachedBlockTail SourceIndex
 SourcePromiseQueryProgram SourcePromiseLocalIndex.
Import ListNotations BlockRecursors.
Unset Implicit Arguments.
Module SourcePromiseRecRecords.
Module Q:=SourcePromiseQueryProgram.
Module B:=InductiveBlocks.
Module D:=BlockRecursors.
Definition ruleK ctor:Q.Program bool:=Q.constant _ ctor(fun found=>match found with
 |Some(CICtor cv _ nf)=>match getAppFn(piResult(cv_type cv))with
 |EConst t _=>Q.constant _ t(fun found=>Q.ret _ (match found with Some(CIInd _ caps)=>caps_ruleK caps&&(nf=?0)|_=>false end))
 |_=>Q.ret _ false end|_=>Q.ret _ false end).
Definition ruleEta ctor:Q.Program bool:=Q.constant _ ctor(fun found=>match found with
 |Some(CICtor cv _ _)=>match getAppFn(piResult(cv_type cv))with
 |EConst t _=>Q.constant _ t(fun found=>Q.ret _ (match found with Some(CIInd tv caps)=>
 caps_eta caps&&Name_eqb(caps_etaCtor caps)ctor&&list_Name_eqb(cv_lparams cv)(cv_lparams tv)|_=>false end))
 |_=>Q.ret _ false end|_=>Q.ret _ false end).
Fixpoint sumRules np cs rhss:Q.Program(list RecRule):=match cs,rhss with
 |(cv,nf)::cs,rhs::rhss=>Q.bind bool _ (ruleK(cv_name cv))(fun k=>
 Q.bind bool _ (ruleEta(cv_name cv))(fun eta=>Q.bind(list RecRule)_(sumRules np cs rhss)(fun rest=>
 Q.ret _ (mkRecRule(cv_name cv)nf np FirePlain rhs k eta::rest))))
 |_,_=>Q.ret _ []end.
Definition stored(cv:ConstantVal)rp m rhss:Q.Program(list RecRule):=Q.bind(list RecRule)_(sumRules(majorNumParams m)(majorCtors m)rhss)(fun rules=>Q.ret _
 (match majorMember m with Some _=>rules|None=>map(fun rl=>mkRecRule(rr_ctor rl)(rr_nfields rl)(rr_ctorParams rl)(auxRuleFire m rp)(rr_rhs rl)(rr_k rl)(rr_eta rl))rules end)).
Fixpoint records p i out:Q.Program(list ConstantInfo):=match out with
 |[]=>Q.ret _ []|(cv,(m,rhss))::rest=>Q.bind(list RecRule)_(stored cv(B.rulePrefixAt p i)m rhss)(fun rules=>
 Q.bind(list ConstantInfo)_(records p(S i)rest)(fun rest=>Q.ret _(CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)rules::rest)))end.
Theorem k_exact constants tables ctor:Q.interpret _ (ruleK ctor)constants tables=D.recRuleKOf constants ctor.
Proof. unfold ruleK,D.recRuleKOf;cbn[Q.interpret];destruct(constants ctor)as[ci|];[destruct ci|];try reflexivity;destruct(getAppFn(piResult(cv_type val)));reflexivity. Qed.
Theorem eta_exact constants tables ctor:Q.interpret _ (ruleEta ctor)constants tables=D.recRuleEtaOf constants ctor.
Proof. unfold ruleEta,D.recRuleEtaOf;cbn[Q.interpret];destruct(constants ctor)as[ci|];[destruct ci|];try reflexivity;destruct(getAppFn(piResult(cv_type val)));reflexivity. Qed.
Theorem sum_exact constants tables np cs:forall rhss,Q.interpret _ (sumRules np cs rhss)constants tables=D.sumRules constants np cs rhss.
Proof.
 induction cs as[|[cv nf]cs IH];intros[|rhs rhss];try reflexivity.
 cbn[sumRules D.sumRules];rewrite Q.bind_interpret,k_exact,Q.bind_interpret,eta_exact,Q.bind_interpret,IH;reflexivity.
Qed.
Theorem stored_exact constants tables cv rp m rhss:Q.interpret _ (stored cv rp m rhss)constants tables=D.tgtStoredRules constants cv rp m rhss.
Proof. unfold stored,D.tgtStoredRules;rewrite Q.bind_interpret,sum_exact;reflexivity. Qed.
Theorem records_exact constants tables p out:forall i,Q.interpret _ (records p i out)constants tables=CachedBlockTail.blockRecInfos constants p i out.
Proof.
 induction out as[|[cv[m rhss]]rest IH];intro i;[reflexivity|cbn[records CachedBlockTail.blockRecInfos]].
 rewrite Q.bind_interpret,stored_exact,Q.bind_interpret,IH;reflexivity.
Qed.
Theorem extend_app fe first second:SourcePromiseLocalIndex.extend fe(first++second)=
 SourcePromiseLocalIndex.extend(SourcePromiseLocalIndex.extend fe second)first.
Proof. induction first;cbn[app SourcePromiseLocalIndex.extend];[reflexivity|rewrite IHfirst;reflexivity]. Qed.
Theorem pushed_exact items:forall fe,SourcePromiseLocalIndex.extend fe(rev items)=CachedBlockTail.pushAll items fe.
Proof.
 induction items;intro fe;cbn[rev CachedBlockTail.pushAll];[reflexivity|rewrite extend_app;cbn[SourcePromiseLocalIndex.extend];apply IHitems].
Qed.
End SourcePromiseRecRecords.
Print Assumptions SourcePromiseRecRecords.records_exact.
Print Assumptions SourcePromiseRecRecords.pushed_exact.
