(** Source-only F3: the actual off-mode anonymous interner retains the
    exact persistent hit or exact append graph and complete NameStores.
    The derived word dd is caller supplied metadata, never a claim about
    physical FNV. Neither typed WF nor any endpoint relation is an input. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
 AguaLArenaProbe AguaLArenaProbeIndexBounds AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaAnonCallObservation AguaLArenaAnonCallStores
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
 AguaLArenaProbe AguaLArenaProbeIndexBounds AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaAnonCallObservation AguaLArenaAnonCallStores
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentAnonExecution.
Local Opaque U W probe.

Definition AnonOffOutcome graph m dd value mf : Prop :=
 (exists h,value=encode h /\ find(fun _ _:unit=>true)(anonRows(persistentNames graph))tt=Some h /\ mf=m) \/
 (find(fun _ _:unit=>true)(anonRows(persistentNames graph))tt=None /\ value=W 0 /\
  NameStores(anonAfter graph false dd)mf).

Theorem anon_off_push_call graph p fuel name growth s d r final dd :
 NameStores graph(heap s) -> nameScratchOpen graph=false ->
 storeProbe(constructorSchema CAnon)(heap s)(W 0)(fun _=>true)true(W 0)nullaryHash=
  [W 0;W 0;locals s 4;d] ->
 lookup p name=Some(exactNullaryPush 33 34(W 34)growth) ->
 step p(exec p fuel)(nullaryPushCall name(W 0))s=Ok(r,final) ->
 r=Normal /\ locals final 3=W 0 /\ NameStores(anonAfter graph false dd)(heap final) /\
 ConstructorFrame CAnon(heap s)(heap final).
Proof.
 intros All Mode Probe Lookup;cbn[nullaryPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 4]s)as[[values mid]|err]eqn:Call;
 cbn[bind];[|discriminate].
 destruct(anon_call_stores_persistent graph p name fuel growth s(locals s 4)d values mid dd
  All Mode Probe Lookup Call)as[Empty[Values[Locals[Stores Frame]]]].
 subst values;intro Run;injection Run as Signal Output;subst r final.
 split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.

Theorem anon_off_body_actual graph p fuel findName pushName growth s r final dd :
 NameStores graph(heap s) -> nameScratchOpen graph=false ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 step p(exec p fuel)(nullaryInternBody findName pushName)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CAnon(heap s)(heap final) /\
 AnonOffOutcome graph(heap s)dd value(heap final).
Proof.
 intros All Mode FindLookup PushLookup Run.
 pose proof All as[Obs[Anon[Str Num]]];pose proof Anon as Store;rewrite Mode in Store.
 pose proof Store as[_[Open[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold nullaryInternBody in Run;cbn[step evalE bind]in Run.
 set(start:=setLoc s 0 nullaryHash)in *.
 destruct(step p(exec p fuel)(nullaryFindCall findName(W 0))start)as[[signal mid]|err]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(nullary_find_call unit word NameKind(constructorSchema CAnon)tt p fuel findName(W 0)start
  (anonRows(persistentNames graph))signal mid ltac:(intros [];reflexivity)
  eq_refl FindLookup Persistent Layout0 Call)as[values[Signal[Output[Probe Result]]]].
 subst signal mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];
 rewrite Values in Run,Probe.
 - assert(HitProbe:storeProbe(constructorSchema CAnon)(heap s)(W 0)(fun _=>true)true(W 0)nullaryHash=
     [W 1;i;j;d]).
   { unfold storeProbe;unfold nullaryProbe in Probe;symmetry;exact Probe. }
   pose proof(proj2(store_probe_hit_index_bounds unit word NameKind(constructorSchema CAnon)
    (fun _ _=>true)(fun _ _ _ _=>True)(fun _ _ _=>nullaryHash)(fun _ _ _ key=>key=W 0)
    (heap s)(W 0)(anonRows(persistentNames graph))(fun _=>true)true(W 0)nullaryHash
    i j d Persistent Layout0 HitProbe))as Bound.
   rewrite nullary_hit_one in Run by reflexivity;cbn[bind]in Run.
   injection Run as Signal Output;subst r final.
   exists(add(W 0)i);split;[reflexivity|split;[apply store_frame_refl|]].
   left;exists(decode(makeHandle(constructorSchema CAnon)(W 0)i));split.
   + rewrite <-(nullary_handle_zero(constructorSchema CAnon)i ltac:(split;reflexivity)).
     symmetry;apply encode_decode;apply schema_handle_fit;
     [apply constructor_schema_wf|reflexivity|exact Bound].
   + split;[exact Found|reflexivity].
 - rewrite nullary_hit_zero in Run by reflexivity;cbn[bind step]in Run.
   set(ready:=setLocs start[2%nat;3%nat;4%nat;5%nat][W 0;W 0;j;d])in *.
   destruct(evalC nullaryOpen ready)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
   assert(On:opened=false)by(apply nullary_open_read with(s:=ready);assumption).
   subst opened;cbn[step bind]in Run.
   destruct(step p(exec p fuel)(nullaryPushCall pushName(W 0))ready)as[[signal after]|err]eqn:Push;
   cbn[bind]in Run;[|discriminate].
   assert(MissProbe:storeProbe(constructorSchema CAnon)(heap ready)(W 0)(fun _=>true)true(W 0)nullaryHash=
     [W 0;W 0;locals ready 4;d]).
   { unfold storeProbe;unfold nullaryProbe in Probe;symmetry;exact Probe. }
   destruct(anon_off_push_call graph p fuel pushName growth ready d signal after dd
    All Mode MissProbe PushLookup Push)as[Signal[Index[Stores Frame]]].
   subst signal;rewrite nullary_return in Run;rewrite Index,add_zero in Run.
   injection Run as Signal Output;subst r final.
   exists(W 0);split;[reflexivity|split;[exact Frame|]].
   right;split;[exact Missing|split;[reflexivity|exact Stores]].
Qed.

Theorem anon_off_invoke_actual graph p fuel name findName pushName growth s values final dd :
 NameStores graph(heap s) -> nameScratchOpen graph=false ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 locals final=locals s /\ exists value,values=[value] /\
 ConstructorFrame CAnon(heap s)(heap final) /\ AnonOffOutcome graph(heap s)dd value(heap final).
Proof.
 intros All Mode Find Push Lookup Run;apply invoke_body with(fd:=exactNullaryIntern findName pushName)in Run;
 [|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(nullaryInternBody findName pushName)
  (State(heap s)(localsInit[]))=Ok(r,last))in Body.
 destruct(anon_off_body_actual graph p fuel findName pushName growth(State(heap s)(localsInit[]))r last dd
  All Mode Find Push Body)as[value[Signal[Frame Outcome]]].
 subst r final;cbn[retVal]in Values;split;[reflexivity|exists value;split;[exact Values|split;assumption]].
Qed.

End AguaLArenaPersistentAnonExecution.
Print Assumptions AguaLArenaPersistentAnonExecution.anon_off_push_call.
Print Assumptions AguaLArenaPersistentAnonExecution.anon_off_body_actual.
Print Assumptions AguaLArenaPersistentAnonExecution.anon_off_invoke_actual.
