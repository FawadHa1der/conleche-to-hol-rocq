(** Every edge in the actual generated call graph is a successful IH
    call to the exact returned recursor row. Its tagged index and value
    are the evaluated generated indices and the applied source field;
    no default lookup branch or class/member positional equation remains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel UnionRec
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping HoleMono FlatTeleAcc
  GeneratedSlotList GeneratedCallData GeneratedCallRun GeneratedCallTarget GeneratedCalleeClass
  SourceRecursorWitness SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallExecution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Section Execution.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(tup:nat->list V->V)(base:nat->V).
Theorem checked:forall ops env0 p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall us c j rhs,
  classGenRule g(classRecOf(readClasses rd)gens)us(GeneratedCallData.classOf rd c)
    (GeneratedCallData.constructor g rd c j)=Some rhs->
  forall xs fs c' point value,
  length xs=length(genPrefix g)->length fs=ctorNumFields(GeneratedCallData.constructor g rd c j)->
  GeneratedCallData.Calls C M H cval env phi tup base(GeneratedCallData.data g rd)xs c j fs
    (UnionRecursion.tagged C M c' point value)->
  exists fvs tail fields i target tele vs indices name args,
    let x:=GeneratedCallData.constructor g rd c j in
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,tail) /\
    targetPiDomsWith fvs(ctorWalked x)=Some fields /\
    i<ctorNumFields x /\nth_error(ctorKinds x)i=Some(FieldRecursive target tele) /\
    ihParts g target tele(nth i fields defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\
    classRecOf(readClasses rd)gens target=Some name /\
    c'=GeneratedCallData.recursor rd target /\c'<length out /\nth_error(readClasses rd)c'=Some target /\
    SourceTargetClasses.major out c'=nth target(genClasses g)defaultMajor /\
    name=cv_name(fst(nth c' out SourceTargetClasses.defaultRow)) /\
    InductiveBlocks.recTgtAt p c'=
      match majorMember(nth target(genClasses g)defaultMajor)with Some m=>m|None=>InductiveBlocks.blockK p end /\
    HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)(map fvarTypeD vs))args /\
    point=tup c'(map(fun e=>interp cval env phi(HoleMonotonicity.consList args(HoleMonotonicity.consList(xs++fs)base))
      (readAt(length(genPrefix g)+ctorNumFields x+length vs)e))indices) /\
    value=SpineModel.apps(nth i fs(P.pt C M))args.
Proof.
  intros ops env0 p params ctors rd initial nested table cvs block out g pre gens classes facts us c j rhs
    generated xs fs c' point value prefix size called.
  destruct(GeneratedCallRun.checked C M H cval env phi tup base g rd(classRecOf(readClasses rd)gens)us c j rhs
    generated xs fs(UnionRecursion.tagged C M c' point value)called)
    as[fvs[tail[fields[i[target[tele[vs[indices[name[args[opened[restored[row[parts[callee[fit equal]]]]]]]]]]]]]]]].
  destruct(GeneratedSlotList.rows_member _ _ _ _ row)as[bound kind].
  pose proof(GeneratedCallTarget.applied C M H cval env phi base _ _ _ _ _ _ _ _ _ _ _
    opened parts xs fs args i prefix size bound fit)as applied.
  unfold GeneratedCallData.targetValue,GeneratedCallData.valuation in equal.
  cbn[GeneratedCallData.callee GeneratedCallData.indices GeneratedCallData.applied]in equal.
  unfold ST in *;rewrite map_map,applied in equal.
  destruct(UnionRecursion.tagged_inj C M H _ _ _ _ _ _ equal)as[position[indexValue fieldValue]].
  subst c'.
  destruct(GeneratedCalleeClass.checked ops env0 env p params ctors rd initial nested table cvs block out g pre gens
    classes facts target name callee)as[recBound[recRow[recMajor[recName recMember]]]].
  exists fvs,tail,fields,i,target,tele,vs,indices,name,args.
  exact(conj opened(conj restored(conj bound(conj kind(conj parts(conj callee(conj eq_refl
    (conj recBound(conj recRow(conj recMajor(conj recName(conj recMember(conj fit(conj indexValue fieldValue)))))))))))))).
Qed.
End Execution.
End GeneratedCallExecution.
Print Assumptions GeneratedCallExecution.checked.
