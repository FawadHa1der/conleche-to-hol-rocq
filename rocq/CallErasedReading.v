(** K53 entry agreement survives semantic reading of the actual rule.
    Erased domains yield identical progressive telescopes, and erased
    indices yield identical argument values. Different recorded entries
    may therefore share the generated call without equal parameter syntax. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecCheck OpenTyping HoleMono FlatTeleAcc ClassFieldFacts
  SourceFieldCallCore SourceCallLeafReading.
Import ListNotations.
Unset Implicit Arguments.
Module CallErasedReading.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenTyping.
Lemma erase_fields:forall ws d,FlatTelescopeAccessibility.readFields d(map eraseFVarTys ws)=
  FlatTelescopeAccessibility.readFields d ws.
Proof.
  induction ws;intro d;[reflexivity|cbn[map FlatTelescopeAccessibility.readFields];unfold readAt at 1;
    rewrite ClassFieldFacts.erased_close,IHws;reflexivity].
Qed.
Theorem fields:forall ws ws',map eraseFVarTys ws=map eraseFVarTys ws'->forall d,
  FlatTelescopeAccessibility.readFields d ws=FlatTelescopeAccessibility.readFields d ws'.
Proof. intros ws ws' equal d;rewrite <-(erase_fields ws d),<-(erase_fields ws' d),equal;reflexivity. Qed.
Theorem arity:forall ws ws',map eraseFVarTys ws=map eraseFVarTys ws'->length ws=length ws'.
Proof. intros ws ws' equal;pose proof(f_equal(@length Expr)equal)as size;rewrite !length_map in size;exact size. Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Theorem result:forall prog i rp fvs fs sigma leaf ws ws',map eraseFVarTys ws=map eraseFVarTys ws'->
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws->
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws'.
Proof.
  intros prog i rp fvs fs sigma leaf ws ws' equal result.
  unfold SourceFieldCallCore.Result;rewrite <-(fields ws ws' equal(rp+length fvs)),<-(arity ws ws' equal).
  exact result.
Qed.
Theorem indices:forall rp fvs fs ys is is',map eraseFVarTys is=map eraseFVarTys is'->
  SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys is=
    SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys is'.
Proof.
  intros rp fvs fs ys is is' equal;unfold SourceCallLeafReading.ruleValues.
  rewrite <-(map_map(readAt(rp+length fvs+length ys))
    (interp(em_cval model)env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(xs++fs)base)))is),
    <-(map_map(readAt(rp+length fvs+length ys))
    (interp(em_cval model)env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(xs++fs)base)))is').
  assert(readings:map(readAt(rp+length fvs+length ys))is=map(readAt(rp+length fvs+length ys))is').
  { unfold readAt;rewrite <-(ClassFieldFacts.erased_map_close is _ _),<-(ClassFieldFacts.erased_map_close is' _ _),equal;reflexivity. }
  rewrite readings;reflexivity.
Qed.
End Reading.
End CallErasedReading.
Print Assumptions CallErasedReading.result.
Print Assumptions CallErasedReading.indices.
