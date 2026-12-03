(** Derive the physical return-word bound from successful intern_ls execution.
    Probe hits retain their slot-derived index bounds; insertions use the
    complete incoming store count bound. No output handle bound is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaStringReadCode AguaLArenaUniverseListRecord
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl
 AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush
 AguaLArenaUniverseListInternComplete AguaLUniverseListHandleBounds.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaStringReadCode AguaLArenaUniverseListRecord
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl
 AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush
 AguaLArenaUniverseListInternComplete AguaLUniverseListHandleBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInternLsHandleFit.
Local Opaque U W universeListHash universeListParam universeListProbe.

Theorem scratch_fit p fuel table findName matchName eqName pushName base s on persistent scratch r final:
 U base<=2147483648->
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->
 UniverseListColumns(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListScratch findName pushName base)s=Ok(r,final)->
 exists value,r=Returned[value] /\U value<hmodulus.
Proof.
 intros Base Hash Rel Eq Match Find Push Run;pose proof Rel as[[_[_[Persistent[Scratch[Layout0 Layout1]]]]]Columns].
 unfold universeListScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 1))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_find_call p fuel findName matchName eqName(W 1)s scratch sig mid Hash Eq Match Find Scratch Layout1 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - pose proof(probe_index(heap s)(W 1)scratch(locals s 0)(locals s 1)i j d Scratch Layout1(eq_sym Probe))as Bound.
   rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
   exists(add base i);split;[reflexivity|apply add_fit;[exact Base|lia]].
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 1))ready)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   assert(MissProbe:universeListProbe(heap ready)(W 1)(locals ready 0)(locals ready 1)=[W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
   destruct(universe_list_push_call_scratch p fuel pushName table ready on persistent scratch d sig after Hash Rel MissProbe Push Allocated)
   as[Signal[Index Updated]].
   subst sig;rewrite universe_list_return,Index in Run;injection Run as Signal Output;subst r final.
   exists(add base(count(constructorSchema CLevels)(heap s)(W 1)));split;[reflexivity|].
   apply add_fit;[exact Base|apply count_bound with(rows:=scratch);exact Scratch].
Qed.

Theorem after_miss_fit p fuel table findName matchName eqName pushName pb sb s on persistent scratch r final:
 U pb<=2147483648->U sb<=2147483648->
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 (on=false->exists d,universeListProbe(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d])->
 step p(exec p fuel)(Seq(Ite universeListOpen(universeListScratch findName pushName sb)Skip)
  (Seq(universeListPushCall pushName(W 0))(universeListReturn pb)))s=Ok(r,final)->
 exists value,r=Returned[value] /\U value<hmodulus.
Proof.
 intros PB SB Hash Rel Eq Match Find Push Probe Run;pose proof Rel as[[_[Open[Persistent Rest]]]Columns].
 cbn[step]in Run;destruct(evalC universeListOpen s)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
 assert(On:opened=on)by(apply universe_list_open_read with(s:=s);assumption).
 subst opened;destruct on.
 - destruct(step p(exec p fuel)(universeListScratch findName pushName sb)s)as[[sig after]|err]eqn:Branch;cbn[bind]in Run;[|discriminate].
   destruct(scratch_fit p fuel table findName matchName eqName pushName sb s true persistent scratch sig after
    SB Hash Rel Eq Match Find Push Branch)as[value[Signal Fit]].
   subst sig;injection Run as Signal Output;subst r final;exists value;split;[reflexivity|exact Fit].
 - cbn[step bind]in Run.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 0))s)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   destruct(Probe eq_refl)as[d MissProbe].
   destruct(universe_list_push_call_persistent p fuel pushName table s persistent scratch d sig after Hash Rel MissProbe Push Allocated)
   as[Signal[Index Updated]].
   subst sig;rewrite universe_list_return,Index in Run;injection Run as Signal Output;subst r final.
   exists(add pb(count(constructorSchema CLevels)(heap s)(W 0)));split;[reflexivity|].
   apply add_fit;[exact PB|apply count_bound with(rows:=persistent);exact Persistent].
Qed.

Theorem tail_fit p fuel table findName matchName eqName pushName pb sb s on persistent scratch r final:
 U pb<=2147483648->U sb<=2147483648->
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListInternTail findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\U value<hmodulus.
Proof.
 intros PB SB Hash Rel Eq Match Find Push Run;pose proof Rel as[[_[_[Persistent[Scratch[Layout0 Layout1]]]]]Columns].
 unfold universeListInternTail in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 0))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_find_call p fuel findName matchName eqName(W 0)s persistent sig mid Hash Eq Match Find Persistent Layout0 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - pose proof(probe_index(heap s)(W 0)persistent(locals s 0)(locals s 1)i j d Persistent Layout0(eq_sym Probe))as Bound.
   rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
   exists(add pb i);split;[reflexivity|apply add_fit;[exact PB|lia]].
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   apply(after_miss_fit p fuel table findName matchName eqName pushName pb sb ready on persistent scratch r final
    PB SB Hash Rel Eq Match Find Push).
   + intro Closed;exists d;symmetry;exact Probe.
   + exact Run.
Qed.

Theorem body_fit p fuel table hashName findName matchName eqName pushName pb sb s on persistent scratch r final:
 U pb<=2147483648->U sb<=2147483648->
 UniverseListColumns(heap s)on persistent scratch->lookup p hashName=Some exactLitHash->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\U value<hmodulus.
Proof.
 intros PB SB Store Hash Eq Match Find Push Run;cbn[universeListInternBody step]in Run.
 destruct(step p(exec p fuel)(universeListInternHash hashName)s)as[[sig mid]|err]eqn:H;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_intern_hash p hashName fuel s sig mid Hash H)as[Signal Output];subst sig mid;cbn[bind]in Run.
 exact(tail_fit p fuel table findName matchName eqName pushName pb sb(universeListInternHashState s)
  on persistent scratch r final PB SB eq_refl Store Eq Match Find Push Run).
Qed.

Theorem invocation p fuel table name hashName findName matchName eqName pushName pb sb s o l on persistent scratch values final:
 U pb<=2147483648->U sb<=2147483648->
 UniverseListColumns(heap s)on persistent scratch->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactUniverseListMatch eqName)->lookup p findName=Some(exactUniverseListFind matchName)->
 lookup p pushName=Some(completeUniverseListPush table)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->U(hd(W 0)values)<hmodulus.
Proof.
 intros PB SB Store Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactUniverseListIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)(State(heap s)(localsInit[o;l]))=Ok(r,last))in Body.
 destruct(body_fit p fuel table hashName findName matchName eqName pushName pb sb(State(heap s)(localsInit[o;l]))
  on persistent scratch r last PB SB Store Hash Eq Match Find Push Body)as[value[Signal Fit]].
 subst r;cbn[retVal]in Values;rewrite Values;exact Fit.
Qed.
End AguaLInternLsHandleFit.
Print Assumptions AguaLInternLsHandleFit.invocation.
