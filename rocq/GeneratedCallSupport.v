(** Name support of every actual recursive call follows from its checked
    generated minor type. Only interpreted syntax is retained; free-variable
    annotations do not introduce extra resolution obligations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono
  FlatTeleAcc ReadNameSupport GeneratedCallData GeneratedCallRun GeneratedMinorReading GeneratedSlotList
  GeneratedIHDepth BlockHoleFacts OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallSupport.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Definition R env e:=ReadNameSupport.resolves env e=true.
Definition Supports env row:=Forall(R env)(GeneratedCallData.domains row) /\
  Forall(R env)(GeneratedCallData.indices row) /\R env(GeneratedCallData.applied row).
Lemma telescope:forall fs body env d,R env(closeTelescope fs d body)->Forall(R env)fs /\R env body.
Proof.
  induction fs;intros body env d supported;[split;[constructor|exact supported]|].
  change(ReadNameSupport.resolves env a &&
    ReadNameSupport.resolves env(abstract1(closeTelescope fs(S d)body)d 0)=true)in supported.
  rewrite ReadNameSupport.abstract in supported.
  apply andb_true_iff in supported as[head tail];destruct(IHfs body env(S d)tail)as[fields result].
  split;[constructor;assumption|exact result].
Qed.
Lemma apps:forall args f env,R env(mkAppN f args)->R env f /\Forall(R env)args.
Proof.
  induction args;intros f env supported;[split;[exact supported|constructor]|].
  destruct(IHargs(EApp f a)env supported)as[head tail].
  apply andb_true_iff in head as[function argument];split;[exact function|constructor;assumption].
Qed.
Lemma read:forall env e d,R env e->R env(readAt d e).
Proof. intros;unfold R,readAt;rewrite ReadNameSupport.close;assumption. Qed.
Lemma fields:forall fs env d,Forall(R env)fs->Forall(R env)(FlatTelescopeAccessibility.readFields d fs).
Proof. induction fs;intros env d supported;[constructor|inversion supported;subst;constructor;[apply read;assumption|apply IHfs;assumption]]. Qed.
Theorem row:forall env g rd x fvs ws l i t tele vs indices ty,
  nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t)->
  GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws l=Some ty->R env ty->
  Supports env(GeneratedCallData.row g rd x fvs ws(i,(t,tele))).
Proof.
  intros env g rd x fvs ws l i t tele vs indices ty selected parts hw hf hm generated supported.
  set(body:=closeTelescope(map fvarTypeD vs)(length(genPrefix g)+ctorNumFields x)
    (mkAppN(motVar g t)(indices++[mkAppN(nth i fvs defaultExpr)vs]))).
  assert(base:GeneratedIHDepth.typ g t tele(nth i ws defaultExpr)(nth i fvs defaultExpr)
    (length(genPrefix g)+ctorNumFields x)=Some body).
  { unfold GeneratedIHDepth.typ;rewrite parts;reflexivity. }
  pose proof(GeneratedIHDepth.depth _ _ _ _ _ _ _ hw hf hm base l)as shifted.
  unfold GeneratedMinorReading.ihType in generated;rewrite(nth_error_nth _ _ (0,(0,0))selected)in generated.
  change(GeneratedIHDepth.typ g t tele(nth i ws defaultExpr)(nth i fvs defaultExpr)
    (length(genPrefix g)+ctorNumFields x+l)=Some ty)in generated.
  rewrite shifted in generated;inversion generated;subst ty.
  destruct(telescope _ _ _ _ supported)as[domains result].
  destruct(apps _ _ _ result)as[motive arguments];apply Forall_app in arguments as[indexes tail].
  inversion tail as[|? ? applied rest];subst.
  rewrite(GeneratedCallRun.row_read _ _ _ _ _ _ _ _ _ _ parts).
  split;[apply fields;exact domains|split].
  - apply Forall_map;apply Forall_forall;intros e inside;apply read;exact(proj1(Forall_forall _ _)indexes e inside).
  - apply read;exact applied.
Qed.
Theorem data:forall env g rd recOf us c j rhs ty,
  classGenRule g recOf us(GeneratedCallData.classOf rd c)(GeneratedCallData.constructor g rd c j)=Some rhs->
  minorTy g(GeneratedCallData.classOf rd c)(GeneratedCallData.constructor g rd c j)(length(genPrefix g))=Some ty->
  R env ty->
  (forall fvs res ws,
    openPisAtFvars(ctorNumFields(GeneratedCallData.constructor g rd c j))
      (ctorDeclared(GeneratedCallData.constructor g rd c j))(length(genPrefix g))=Some(fvs,res)->
    targetPiDomsWith fvs(ctorWalked(GeneratedCallData.constructor g rd c j))=Some ws->
    forall i t tele,In(i,(t,tele))(GeneratedSlotList.rows(GeneratedCallData.constructor g rd c j))->
    Scoped(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))(nth i ws defaultExpr) /\
    Scoped(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))(motVar g t))->
  Forall(Supports env)(GeneratedCallData.data g rd c j).
Proof.
  intros env g rd recOf us c j rhs ty rule minor supported scopes.
  destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ minor)as[fvs[res[ws[ihs[opened[restored[types shape]]]]]]].
  rewrite shape in supported;destruct(telescope _ _ _ _ supported)as[fieldsSupport resultSupport].
  apply Forall_app in fieldsSupport as[rawSupport ihSupport].
  destruct(GeneratedCallRun.rows _ _ _ _ _ _ rule)as[fvs'[res'[ws'[opened'[restored' parts]]]]].
  rewrite opened in opened';inversion opened';subst fvs' res';rewrite restored in restored';inversion restored';subst ws'.
  unfold GeneratedCallData.data;rewrite opened,restored;apply Forall_map;apply Forall_forall.
  intros[i[t tele]]inside;apply In_nth_error in inside as[l selected].
  destruct(parts i t tele(nth_error_In _ _ selected))as[vs[indices[name[part called]]]].
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ types)as[count indexed].
  assert(seqAt:nth_error(seq 0(length(GeneratedSlotList.rows(GeneratedCallData.constructor g rd c j))))l=Some l).
  { rewrite nth_error_seq;assert(bound:(l<?length(GeneratedSlotList.rows(GeneratedCallData.constructor g rd c j)))=true).
    { apply Nat.ltb_lt;apply nth_error_Some;rewrite selected;discriminate. }
    rewrite bound;reflexivity. }
  destruct(indexed l l seqAt)as[ih[ihAt ihGenerated]].
  destruct(scopes fvs res ws opened restored i t tele(nth_error_In _ _ selected))as[walked motive].
  assert(field:Scoped(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))(nth i fvs defaultExpr)).
  { destruct(GeneratedSlotList.rows_member _ _ _ _(nth_error_In _ _ selected))as[ib kind].
    destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[len vars].
    destruct(vars i(nth i fvs defaultExpr)ltac:(apply nth_error_nth';lia))as[fieldType equal].
    rewrite equal;split;cbn[fvarRange bvarBound];lia. }
  exact(row env g rd _ fvs ws l i t tele vs indices ih selected part walked field motive ihGenerated
    (proj1(Forall_forall _ _)ihSupport ih(nth_error_In _ _ ihAt))).
Qed.
End GeneratedCallSupport.
Print Assumptions GeneratedCallSupport.data.
