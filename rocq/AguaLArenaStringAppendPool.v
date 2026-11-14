(** Actual four-word string-record append retains allocated pool ranges.
    The new offset and size are checked against the existing frontier; old
    records and the opposite tier retain their exact physical fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendControl AguaLArenaAppendOtherCount
  AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaConstructorAppendFrame AguaLArenaProtectedAppend AguaLArenaProtectedObservations
  AguaLArenaPool AguaLArenaNamePoolBounded.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendControl AguaLArenaAppendOtherCount
  AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaConstructorAppendFrame AguaLArenaProtectedAppend AguaLArenaProtectedObservations
  AguaLArenaPool AguaLArenaNamePoolBounded.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringAppendPool.
Local Opaque word byte U W add mul.
Theorem name_pool_bounded_arrays before after :
  words after(tier0 1)=words before(tier0 1) ->
  (forall t,words after(tierA 35 t)=words before(tierA 35 t)) ->
  NamePoolBounded before -> NamePoolBounded after.
Proof.
  intros Control Records Bounds t i Tier Index;unfold count,readWord in Index.
  rewrite Control in Index;unfold field,poolTop,readWord;change(recordArray(constructorSchema CStr))with 35%nat.
  rewrite Control,Records;apply Bounds;assumption.
Qed.
Theorem string_append_pool_bounded m t pre o l h j :
  U t<2 -> PushRoom(constructorSchema CStr)m t ->
  bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true ->
  (forall u,U u<2 -> U(count(constructorSchema CStr)m u)<=67108864) ->
  U o+U l<=U(poolTop m) -> NamePoolBounded m ->
  NamePoolBounded(appendRecord(constructorSchema CStr)m t[pre;o;l;h]j(count(constructorSchema CStr)m t)h).
Proof.
  intros Tier Room Control Counts Fresh Bounds u i UT Index.
  set(s:=constructorSchema CStr)in *.
  assert(Small:U(count s m t)<1073741824).
  { pose proof(proj1 Room)as Bound;change(U(count s m t)<67108864)in Bound;lia. }
  assert(Top:poolTop(appendRecord s m t[pre;o;l;h]j(count s m t)h)=poolTop m).
  { unfold poolTop;apply protected_pool_top with(c:=CStr);apply append_constructor_frame;exact Tier. }
  rewrite Top.
  destruct(Z.eq_dec(U u)(U t))as[Same|Different].
  - apply U_injective in Same;subst u.
    rewrite append_count in Index by(try apply constructor_schema_wf;assumption).
    rewrite add_unsigned,one_unsigned,Z.mod_small in Index by(unfold wordModulus;pose proof(U_range(count s m t));lia).
    assert(Choice:U i<U(count s m t) \/ i=count s m t).
    { destruct(Z_lt_dec(U i)(U(count s m t)));[auto|right;apply U_injective;lia]. }
    destruct Choice as[Old|New].
    + assert(Fields:forall f,U f<4 -> field s(appendRecord s m t[pre;o;l;h]j(count s m t)h)t i f=field s m t i f).
      { intros f F;apply append_field_old;try apply constructor_schema_wf;try assumption;
          [lia|reflexivity|right;intro Equal;subst i;lia]. }
      rewrite(Fields(W 1)eq_refl),(Fields(W 2)eq_refl);apply Bounds;assumption.
    + subst i;rewrite !append_complete_field by(try apply constructor_schema_wf;try exact Room;reflexivity);exact Fresh.
  - assert(Apart:t<>u)by(intro Equal;subst;contradiction).
    rewrite append_count_other in Index by(try apply constructor_schema_wf;assumption).
    assert(Fields:forall f,U f<4 -> field s(appendRecord s m t[pre;o;l;h]j(count s m t)h)u i f=field s m u i f).
    { intros f F;apply append_field_old;try apply constructor_schema_wf;try assumption.
      - specialize(Counts u UT);lia.
      - reflexivity.
      - left;congruence. }
    rewrite(Fields(W 1)eq_refl),(Fields(W 2)eq_refl);apply Bounds;assumption.
Qed.
Print Assumptions string_append_pool_bounded.
End AguaLArenaStringAppendPool.
