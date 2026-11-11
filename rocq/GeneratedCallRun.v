(** A successful classGenRule discharges every fallback in genIhdAV.
    Every actual graph call has a checked recursive row, successful ihParts
    and callee lookup, fitting generated domains and its exact tagged value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics UnionRec
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono FlatTeleAcc GeneratedSlotList
  GeneratedLambdaReading GeneratedCallData.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallRun.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma filter_inputs:forall A B(f:A->option(option B))xs out,optionFilterMapM f xs=Some out->
  forall x,In x xs->exists value,f x=Some value.
Proof.
  intros A B f xs;induction xs as[|x xs IH];intros out run y inside;[contradiction|].
  cbn[optionFilterMapM]in run;destruct(f x)as[value|]eqn:found;try discriminate.
  destruct(optionFilterMapM f xs)as[rest|]eqn:tail;try discriminate.
  destruct inside as[<-|inside];[exists value;exact found|exact(IH rest eq_refl y inside)].
Qed.
Theorem rows:forall g recOf us c x rhs,classGenRule g recOf us c x=Some rhs->
  exists fvs rest ws,openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,rest) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    forall i t tele,In(i,(t,tele))(GeneratedSlotList.rows x)->exists vs indices name,
      ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\recOf t=Some name.
Proof.
  intros g recOf us c x rhs run;destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ run)
    as[rest[fvs[ws[ihs[opened[restored[generated tail]]]]]]].
  exists fvs,rest,ws;split;[exact opened|split;[exact restored|]].
  intros i t tele member;destruct(GeneratedSlotList.rows_member _ _ _ _ member)as[bound kind].
  destruct(filter_inputs _ _ _ _ _ generated i ltac:(apply in_seq;lia))as[value done].
  unfold GeneratedLambdaReading.ihGenerate in done;rewrite(nth_error_nth _ _ FieldOrdinary kind)in done.
  destruct(ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x))as[[vs indices]|]eqn:parts;try discriminate.
  destruct(recOf t)as[name|]eqn:called;try discriminate;exists vs,indices,name;auto.
Qed.
Lemma row_read:forall g rd x fvs ws i t tele vs indices,
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  GeneratedCallData.row g rd x fvs ws(i,(t,tele))=
  GeneratedCallData.mkData(GeneratedCallData.recursor rd t)
    (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)(map fvarTypeD vs))
    (map(readAt(length(genPrefix g)+ctorNumFields x+length vs))indices)
    (readAt(length(genPrefix g)+ctorNumFields x+length vs)(mkAppN(nth i fvs defaultExpr)vs)).
Proof. intros;unfold GeneratedCallData.row;cbn[fst snd];rewrite H;reflexivity. Qed.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(tup:nat->list V->V)(base:nat->V).
Theorem checked:forall g rd recOf us c j rhs,
  classGenRule g recOf us(GeneratedCallData.classOf rd c)(GeneratedCallData.constructor g rd c j)=Some rhs->
  forall prefix fields target,
  GeneratedCallData.Calls C M H cval env phi tup base(GeneratedCallData.data g rd)prefix c j fields target->
  exists fvs rest ws i t tele vs indices name args,
    let x:=GeneratedCallData.constructor g rd c j in
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,rest) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\In(i,(t,tele))(GeneratedSlotList.rows x) /\
    ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\recOf t=Some name /\
    HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(prefix++fields)base)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)(map fvarTypeD vs))args /\
    target=GeneratedCallData.targetValue C M H cval env phi tup base
      (GeneratedCallData.mkData(GeneratedCallData.recursor rd t)
        (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)(map fvarTypeD vs))
        (map(readAt(length(genPrefix g)+ctorNumFields x+length vs))indices)
        (readAt(length(genPrefix g)+ctorNumFields x+length vs)(mkAppN(nth i fvs defaultExpr)vs)))prefix fields args.
Proof.
  intros g rd recOf us c j rhs run prefix fields target called.
  destruct(rows _ _ _ _ _ _ run)as[fvs[rest[ws[opened[restored done]]]]].
  apply(GeneratedCallData.row_call C M H cval env phi tup base g rd c j _ fvs ws prefix fields target
    eq_refl(ex_intro _ rest opened)restored)in called.
  destruct called as[[i[t tele]][member[args[fit equal]]]].
  destruct(done i t tele member)as[vs[indices[name[parts callee]]]].
  rewrite(row_read _ _ _ _ _ _ _ _ _ _ parts)in fit,equal;cbn[GeneratedCallData.domains]in fit.
  exists fvs,rest,ws,i,t,tele,vs,indices,name,args;repeat split;assumption.
Qed.
End Calls.
End GeneratedCallRun.
Print Assumptions GeneratedCallRun.checked.
