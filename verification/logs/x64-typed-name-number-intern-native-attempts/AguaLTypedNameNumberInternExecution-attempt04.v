(** All four REAL numeric-name interner branches, preserving their exact
    physical post-store identity. Successful probes retain index bounds;
    misses retain actual checked-push/growth NameStores and frames. This
    strengthens the old existential NumberPost without assuming an output
    graph, successful semantic readback, or interner-correctness oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
 AguaLArenaProbeIndexBounds AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel
 AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind
 AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLTypedNameNumberInternPush.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
 AguaLArenaProbeIndexBounds AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel
 AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind
 AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLTypedNameNumberInternPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberInternExecution.
Local Opaque U W nameNumberProbe fnvPair.

Definition NumberScratchOutcome graph m pre num dd value mf : Prop :=
 (exists i,value=makeHandle(constructorSchema CNum)(W 1)i /\
  U i<nodeCapacity(constructorSchema CNum) /\
  find pairEq(numRows(scratchNames graph))(pre,num)=Some(decode(makeHandle(constructorSchema CNum)(W 1)i)) /\
  mf=m) \/
 (find pairEq(numRows(scratchNames graph))(pre,num)=None /\
  value=makeHandle(constructorSchema CNum)(W 1)(count(constructorSchema CNum)m(W 1)) /\
  NameStores(numberAfter graph m true pre num dd)mf).

Definition NumberActualOutcome graph m pre num dd value mf : Prop :=
 (exists i,value=makeHandle(constructorSchema CNum)(W 0)i /\
  U i<nodeCapacity(constructorSchema CNum) /\
  find pairEq(numRows(persistentNames graph))(pre,num)=Some(decode(makeHandle(constructorSchema CNum)(W 0)i)) /\
  mf=m) \/
 (find pairEq(numRows(persistentNames graph))(pre,num)=None /\
  nameScratchOpen graph=true /\
  NumberScratchOutcome graph m pre num dd value mf) \/
 (find pairEq(numRows(persistentNames graph))(pre,num)=None /\
  nameScratchOpen graph=false /\
  value=makeHandle(constructorSchema CNum)(W 0)(count(constructorSchema CNum)m(W 0)) /\
  NameStores(numberAfter graph m false pre num dd)mf).

Lemma number_probe_bound m t tb pre num i j d :
 NameNumberTier m t tb -> TierLayout(constructorSchema CNum)m t ->
 nameNumberProbe m t pre num=[W 1;i;j;d] -> U i<nodeCapacity(constructorSchema CNum).
Proof.
 idtac "NUMEXEC-1-BEGIN".
 intros Rel Layout Probe.
 Local Transparent nameNumberProbe.
 unfold nameNumberProbe in Probe.
 Local Opaque nameNumberProbe.
 idtac "NUMEXEC-1-PROBE-UNFOLDED".
 pose proof(proj2(store_probe_hit_index_bounds(word*word)word NameKind(constructorSchema CNum)
  pairEq NameNumberRecord nameNumberHash(fun m t i key=>key=nameNumberHash m t i)
  m t tb(nameNumberMatch m t pre num)false(fnvPair pre num)(fnvPair pre num)i j d Rel Layout Probe))as Bound.
 exact Bound.

 idtac "NUMEXEC-1-END".
Qed.

Theorem number_scratch_actual graph p fuel findName pushName sb s r final dd :
 NameStores graph(heap s) -> nameScratchOpen graph=true ->
 locals s 2=fnvPair(locals s 0)(locals s 1) ->
 sb=makeHandle(constructorSchema CNum)(W 1)(W 0) ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 step p(exec p fuel)(packedScratch findName pushName sb)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CNum(heap s)(heap final) /\
 NumberScratchOutcome graph(heap s)(locals s 0)(locals s 1)dd value(heap final).
Proof.
 idtac "NUMEXEC-2-BEGIN".
 intros Stores Mode Hash SB Find Push Run.
 pose proof Stores as[_[_[_[_[_[Persistent[Scratch[Layout0 Layout1]]]]]]]].
 unfold packedScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(packedFindCall findName(W 1))s)as[[signal mid]|err]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(number_find_call p fuel findName(W 1)s(numRows(scratchNames graph))signal mid
  Hash Find Scratch Layout1 Call)as[values[Signal[Output[Probe Result]]]].
 subst signal mid;destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]];rewrite Values in Run,Probe.
 - rewrite packed_hit_one in Run by reflexivity;cbn[bind]in Run.
   injection Run as Signal Output;subst r final.
   exists(add sb i);split;[reflexivity|split;[apply store_frame_refl|left]].
   exists i;split;[rewrite SB;symmetry;apply handle_from_base|split].
   + exact(number_probe_bound(heap s)(W 1)(numRows(scratchNames graph))(locals s 0)(locals s 1)
      i j d Scratch Layout1(eq_sym Probe)).
   + split;[exact Hit|reflexivity].
 - rewrite packed_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(packedPushCall pushName(W 1))ready)as[[signal after]|err]eqn:Allocated;
    cbn[bind]in Run;[|discriminate].
   assert(MissProbe:nameNumberProbe(heap ready)(W 1)(locals ready 0)(locals ready 1)=
    [W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
   destruct(number_push_call_stores graph p pushName fuel ready true d signal after dd
    Stores Mode MissProbe Push Allocated)as[Signal[Index[Post Frame]]].
   subst signal;rewrite packed_return in Run;injection Run as Signal Output;subst r final.
   exists(add sb(locals after 5));split;[reflexivity|split;[exact Frame|right]].
   split;[exact Miss|split;[rewrite Index,SB;symmetry;apply handle_from_base|exact Post]].

 idtac "NUMEXEC-2-END".
Qed.

Theorem number_body_actual graph p fuel findName pushName pb sb s r final dd :
 NameStores graph(heap s) -> WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 step p(exec p fuel)(numberInternBody findName pushName pb sb)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CNum(heap s)(heap final) /\
 NumberActualOutcome graph(heap s)(locals s 0)(locals s 1)dd value(heap final).
Proof.
 idtac "NUMEXEC-3-BEGIN".
 intros Stores[PB SB]Find Push Run.
 pose proof Stores as[Obs[_[_[_[Open[Persistent[Scratch[Layout0 Layout1]]]]]]]].
 change(step p(exec p fuel)(Seq(packedFindCall findName(W 0))(Seq(packedHit pb)
  (Seq(Ite packedOpen(packedScratch findName pushName sb)Skip)
   (Seq(packedPushCall pushName(W 0))(packedReturn pb)))))
  (setLoc s 2(fnvPair(locals s 0)(locals s 1)))=Ok(r,final))in Run.
 set(start:=setLoc s 2(fnvPair(locals s 0)(locals s 1)))in *.
 cbn[step]in Run.
 destruct(step p(exec p fuel)(packedFindCall findName(W 0))start)as[[signal mid]|err]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(number_find_call p fuel findName(W 0)start(numRows(persistentNames graph))signal mid
  eq_refl Find Persistent Layout0 Call)as[values[Signal[Output[Probe Result]]]].
 subst signal mid;destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]];rewrite Values in Run,Probe.
 - rewrite packed_hit_one in Run by reflexivity;cbn[bind]in Run.
   injection Run as Signal Output;subst r final.
   exists(add pb i);split;[reflexivity|split;[apply store_frame_refl|left]].
   exists i;split;[rewrite PB;symmetry;apply handle_from_base|split].
   + exact(number_probe_bound(heap s)(W 0)(numRows(persistentNames graph))(locals s 0)(locals s 1)
      i j d Persistent Layout0(eq_sym Probe)).
   + split;[exact Hit|reflexivity].
 - rewrite packed_hit_zero in Run by reflexivity;cbn[bind step]in Run.
   set(ready:=setLocs start[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(evalC packedOpen ready)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
   assert(On:opened=nameScratchOpen graph)by(apply packed_open_read with(s:=ready);assumption).
   destruct opened.
   + destruct(step p(exec p fuel)(packedScratch findName pushName sb)ready)as[[signal after]|err]eqn:Branch;
      cbn[bind]in Run;[|discriminate].
     destruct(number_scratch_actual graph p fuel findName pushName sb ready signal after dd
      Stores(eq_sym On)eq_refl SB Find Push Branch)as[value[Signal[Frame Outcome]]].
     subst signal;injection Run as Signal Output;subst r final.
     exists value;split;[reflexivity|split;[exact Frame|right;left]].
     split;[exact Miss|split;[symmetry;exact On|exact Outcome]].
   + cbn[step bind]in Run.
     destruct(step p(exec p fuel)(packedPushCall pushName(W 0))ready)as[[signal after]|err]eqn:Allocated;
      cbn[bind]in Run;[|discriminate].
     assert(MissProbe:nameNumberProbe(heap ready)(W 0)(locals ready 0)(locals ready 1)=
      [W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
     destruct(number_push_call_stores graph p pushName fuel ready false d signal after dd
      Stores(eq_sym On)MissProbe Push Allocated)as[Signal[Index[Post Frame]]].
     subst signal;rewrite packed_return in Run;injection Run as Signal Output;subst r final.
     exists(add pb(locals after 5));split;[reflexivity|split;[exact Frame|right;right]].
     split;[exact Miss|split;[symmetry;exact On|split]].
     * rewrite Index,PB;symmetry;apply handle_from_base.
     * exact Post.

 idtac "NUMEXEC-3-END".
Qed.

Theorem number_invoke_actual graph p fuel name findName pushName pb sb s pre num values final dd :
 NameStores graph(heap s) -> WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 lookup p name=Some(exactNumberIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[pre;num]s=Ok(values,final) ->
 locals final=locals s /\ exists value,values=[value] /\
 ConstructorFrame CNum(heap s)(heap final) /\
 NumberActualOutcome graph(heap s)pre num dd value(heap final).
Proof.
 idtac "NUMEXEC-4-BEGIN".
 intros Stores Bases Find Push Lookup Run.
 apply invoke_body with(fd:=exactNumberIntern findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(numberInternBody findName pushName pb sb)
  (State(heap s)(localsInit[pre;num]))=Ok(r,last))in Body.
 destruct(number_body_actual graph p fuel findName pushName pb sb
  (State(heap s)(localsInit[pre;num]))r last dd Stores Bases Find Push Body)
  as[value[Signal[Frame Outcome]]].
 subst r;cbn[retVal]in Values;subst final;split;[reflexivity|].
 exists value;split;[exact Values|split;assumption].

 idtac "NUMEXEC-4-END".
Qed.

End AguaLTypedNameNumberInternExecution.
Print Assumptions AguaLTypedNameNumberInternExecution.number_scratch_actual.
Print Assumptions AguaLTypedNameNumberInternExecution.number_body_actual.
Print Assumptions AguaLTypedNameNumberInternExecution.number_invoke_actual.
