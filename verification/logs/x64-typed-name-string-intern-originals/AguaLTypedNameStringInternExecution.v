(** Source-only four-branch execution of the actual string interner. The
    physical hash is computed by its real lit_hash call. Probe results and
    indices are preserved; allocating branches expose exact append stores.
    RSlice is preserved across real append and optional slot growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordInternModel
 AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaStringFreshDenotation
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaStringInternControl AguaLArenaStringInternFind AguaLArenaStringInternHash
 AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLTypedNameStringFind
 AguaLTypedNameStringInternLifetime.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordInternModel
 AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaStringFreshDenotation
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaStringInternControl AguaLArenaStringInternFind AguaLArenaStringInternHash
 AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLTypedNameStringFind
 AguaLTypedNameStringInternLifetime.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternExecution.
Local Opaque U W nameStringProbe AguaLArenaNameStringHash.nameStringHash.

Definition StringScratchOutcome graph m pre payload dd value mf : Prop :=
 (exists i,value=makeHandle(constructorSchema CStr)(W 1)i /\
  U i<nodeCapacity(constructorSchema CStr) /\
  find nameStrEq(strRows(scratchNames graph))(pre,payload)=
   Some(decode(makeHandle(constructorSchema CStr)(W 1)i)) /\ mf=m) \/
 (find nameStrEq(strRows(scratchNames graph))(pre,payload)=None /\
  value=makeHandle(constructorSchema CStr)(W 1)(count(constructorSchema CStr)m(W 1)) /\
  NameStores(stringAfter graph m true pre payload dd)mf).

Definition StringActualOutcome graph m pre payload dd value mf : Prop :=
 (exists i,value=makeHandle(constructorSchema CStr)(W 0)i /\
  U i<nodeCapacity(constructorSchema CStr) /\
  find nameStrEq(strRows(persistentNames graph))(pre,payload)=
   Some(decode(makeHandle(constructorSchema CStr)(W 0)i)) /\ mf=m) \/
 (find nameStrEq(strRows(persistentNames graph))(pre,payload)=None /\
  nameScratchOpen graph=true /\ StringScratchOutcome graph m pre payload dd value mf) \/
 (find nameStrEq(strRows(persistentNames graph))(pre,payload)=None /\
  nameScratchOpen graph=false /\
  value=makeHandle(constructorSchema CStr)(W 0)(count(constructorSchema CStr)m(W 0)) /\
  NameStores(stringAfter graph m false pre payload dd)mf).

Theorem string_scratch_actual graph p fuel findName matchName eqName pushName sb s r final dd :
 NameStores graph(heap s) -> nameScratchOpen graph=true ->
 PoolSliceLive(heap s)(locals s 1)(locals s 2) ->
 (scratchFlag(heap s)=W 0 -> U(locals s 1)<1099511627776) -> NameStringSlices(heap s) ->
 locals s 3=AguaLArenaNameStringHash.nameStringHash(locals s 0)
  (namePoolBytes(heap s)(locals s 1)(locals s 2)) ->
 sb=makeHandle(constructorSchema CStr)(W 1)(W 0) ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 step p(exec p fuel)(stringScratch findName pushName sb)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CStr(heap s)(heap final) /\
 NameStringSlices(heap final) /\
 StringScratchOutcome graph(heap s)(locals s 0)(namePoolBytes(heap s)(locals s 1)(locals s 2))dd value(heap final).
Proof.
 intros Stores Mode Slice Offset Slices Hash SB Eq Match Find Push Run.
 pose proof Stores as[_[_[Store _]]];destruct Store as[_[_[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold stringScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(stringFindCall findName(W 1))s)as[[signal mid]|err]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(string_find_call p fuel findName matchName eqName(W 1)s(strRows(scratchNames graph))signal mid
  Hash Eq Match Find Scratch Layout1 Call)as[values[Signal[Output[Probe Result]]]].
 subst signal mid;destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]];rewrite Values in Run,Probe.
 - rewrite string_hit_one in Run by reflexivity;cbn[bind]in Run.
   injection Run as Signal Output;subst r final.
   exists(add sb i);split;[reflexivity|split;[apply store_frame_refl|split;[exact Slices|left]]].
   exists i;split;[rewrite SB;symmetry;apply handle_from_base|split].
   + exact(proj2(string_probe_bounds(heap s)(W 1)(strRows(scratchNames graph))
      (locals s 0)(locals s 1)(locals s 2)i j d Scratch Layout1(eq_sym Probe))).
   + split;[exact Hit|reflexivity].
 - rewrite string_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[5%nat;6%nat;7%nat;8%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(stringPushCall pushName(W 1))ready)as[[signal after]|err]eqn:Allocated;
    cbn[bind]in Run;[|discriminate].
   assert(MissProbe:nameStringProbe(heap ready)(W 1)(locals ready 0)(locals ready 1)(locals ready 2)=
    [W 0;W 0;locals ready 7;d])by(symmetry;exact Probe).
   destruct(string_push_call_lifetime_stores graph p pushName fuel ready true d signal after dd
    Stores Mode Slice Offset Slices Hash MissProbe Push Allocated)as[Signal[Index[Post[AfterSlices Frame]]]].
   subst signal;rewrite string_return in Run;injection Run as Signal Output;subst r final.
   exists(add sb(locals after 6));split;[reflexivity|split;[exact Frame|split;[exact AfterSlices|right]]].
   split;[exact Miss|split;[rewrite Index,SB;symmetry;apply handle_from_base|exact Post]].
Qed.

Theorem string_tail_actual graph p fuel findName matchName eqName pushName pb sb s r final dd :
 NameStores graph(heap s) -> WordBases(constructorSchema CStr)pb sb ->
 PoolSliceLive(heap s)(locals s 1)(locals s 2) ->
 (scratchFlag(heap s)=W 0 -> U(locals s 1)<1099511627776) -> NameStringSlices(heap s) ->
 locals s 3=AguaLArenaNameStringHash.nameStringHash(locals s 0)
  (namePoolBytes(heap s)(locals s 1)(locals s 2)) ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 step p(exec p fuel)(stringInternTail findName pushName pb sb)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CStr(heap s)(heap final) /\
 NameStringSlices(heap final) /\
 StringActualOutcome graph(heap s)(locals s 0)(namePoolBytes(heap s)(locals s 1)(locals s 2))dd value(heap final).
Proof.
 intros Stores[PB SB]Slice Offset Slices Hash Eq Match Find Push Run.
 pose proof Stores as[_[_[Store _]]];destruct Store as[_[Open[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold stringInternTail in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(stringFindCall findName(W 0))s)as[[signal mid]|err]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(string_find_call p fuel findName matchName eqName(W 0)s(strRows(persistentNames graph))signal mid
  Hash Eq Match Find Persistent Layout0 Call)as[values[Signal[Output[Probe Result]]]].
 subst signal mid;destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]];rewrite Values in Run,Probe.
 - rewrite string_hit_one in Run by reflexivity;cbn[bind]in Run.
   injection Run as Signal Output;subst r final.
   exists(add pb i);split;[reflexivity|split;[apply store_frame_refl|split;[exact Slices|left]]].
   exists i;split;[rewrite PB;symmetry;apply handle_from_base|split].
   + exact(proj2(string_probe_bounds(heap s)(W 0)(strRows(persistentNames graph))
      (locals s 0)(locals s 1)(locals s 2)i j d Persistent Layout0(eq_sym Probe))).
   + split;[exact Hit|reflexivity].
 - rewrite string_hit_zero in Run by reflexivity;cbn[bind step]in Run.
   set(ready:=setLocs s[5%nat;6%nat;7%nat;8%nat][W 0;W 0;j;d])in *.
   destruct(evalC stringOpen ready)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
   assert(On:opened=nameScratchOpen graph)by(apply string_open_read with(s:=ready);assumption).
   destruct opened.
   + destruct(step p(exec p fuel)(stringScratch findName pushName sb)ready)as[[signal after]|err]eqn:Branch;
      cbn[bind]in Run;[|discriminate].
     destruct(string_scratch_actual graph p fuel findName matchName eqName pushName sb ready signal after dd
      Stores(eq_sym On)Slice Offset Slices Hash SB Eq Match Find Push Branch)
      as[value[Signal[Frame[AfterSlices Outcome]]]].
     subst signal;injection Run as Signal Output;subst r final.
     exists value;split;[reflexivity|split;[exact Frame|split;[exact AfterSlices|right;left]]].
     split;[exact Miss|split;[symmetry;exact On|exact Outcome]].
   + cbn[step bind]in Run.
     destruct(step p(exec p fuel)(stringPushCall pushName(W 0))ready)as[[signal after]|err]eqn:Allocated;
      cbn[bind]in Run;[|discriminate].
     assert(MissProbe:nameStringProbe(heap ready)(W 0)(locals ready 0)(locals ready 1)(locals ready 2)=
      [W 0;W 0;locals ready 7;d])by(symmetry;exact Probe).
     destruct(string_push_call_lifetime_stores graph p pushName fuel ready false d signal after dd
      Stores(eq_sym On)Slice Offset Slices Hash MissProbe Push Allocated)
      as[Signal[Index[Post[AfterSlices Frame]]]].
     subst signal;rewrite string_return in Run;injection Run as Signal Output;subst r final.
     exists(add pb(locals after 6));split;[reflexivity|split;[exact Frame|split;[exact AfterSlices|right;right]]].
     split;[exact Miss|split;[symmetry;exact On|split]].
     * rewrite Index,PB;symmetry;apply handle_from_base.
     * exact Post.
Qed.

Theorem string_body_actual graph p fuel hashName findName matchName eqName pushName pb sb s r final dd :
 NameStores graph(heap s) -> WordBases(constructorSchema CStr)pb sb ->
 PoolSliceLive(heap s)(locals s 1)(locals s 2) ->
 (scratchFlag(heap s)=W 0 -> U(locals s 1)<1099511627776) -> NameStringSlices(heap s) ->
 lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
 lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 step p(exec p fuel)(stringInternBody hashName findName pushName pb sb)s=Ok(r,final) ->
 exists value,r=Returned[value] /\ ConstructorFrame CStr(heap s)(heap final) /\
 NameStringSlices(heap final) /\
 StringActualOutcome graph(heap s)(locals s 0)(namePoolBytes(heap s)(locals s 1)(locals s 2))dd value(heap final).
Proof.
 intros Stores Bases Slice Offset Slices Hash Eq Match Find Push Run;cbn[stringInternBody step]in Run.
 destruct(step p(exec p fuel)(stringInternHash hashName)s)as[[signal mid]|err]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(string_intern_hash p hashName fuel s signal mid Hash Call)as[Signal Output];subst signal mid.
 cbn[bind]in Run.
 exact(string_tail_actual graph p fuel findName matchName eqName pushName pb sb(stringInternHashState s)
  r final dd Stores Bases Slice Offset Slices eq_refl Eq Match Find Push Run).
Qed.

Theorem string_invoke_actual graph p fuel name hashName findName matchName eqName pushName pb sb
 state pre offset length values final dd :
 NameStores graph(heap state) -> WordBases(constructorSchema CStr)pb sb ->
 PoolSliceLive(heap state)offset length ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) -> NameStringSlices(heap state) ->
 lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
 lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 lookup p name=Some(exactStringIntern hashName findName pushName pb sb) ->
 invoke p(exec p fuel)name[pre;offset;length]state=Ok(values,final) ->
 locals final=locals state /\ exists value,values=[value] /\
 ConstructorFrame CStr(heap state)(heap final) /\ NameStringSlices(heap final) /\
 StringActualOutcome graph(heap state)pre(namePoolBytes(heap state)offset length)dd value(heap final).
Proof.
 intros Stores Bases Slice Offset Slices Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactStringIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(stringInternBody hashName findName pushName pb sb)
  (State(heap state)(localsInit[pre;offset;length]))=Ok(r,last))in Body.
 destruct(string_body_actual graph p fuel hashName findName matchName eqName pushName pb sb
  (State(heap state)(localsInit[pre;offset;length]))r last dd
  Stores Bases Slice Offset Slices Hash Eq Match Find Push Body)
  as[value[Signal[Frame[AfterSlices Outcome]]]].
 subst r;cbn[retVal]in Values;subst final;split;[reflexivity|].
 exists value;split;[exact Values|split;[exact Frame|split;assumption]].
Qed.

End AguaLTypedNameStringInternExecution.
Print Assumptions AguaLTypedNameStringInternExecution.string_scratch_actual.
Print Assumptions AguaLTypedNameStringInternExecution.string_tail_actual.
Print Assumptions AguaLTypedNameStringInternExecution.string_body_actual.
Print Assumptions AguaLTypedNameStringInternExecution.string_invoke_actual.
