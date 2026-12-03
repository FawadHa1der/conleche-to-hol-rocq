(** A successful real push has room because its proved resulting tier
    contains one additional row and still satisfies the physical capacity
    bound. Hits impose no free-space condition. These are consequences of
    the original four-branch outcomes, not supplied allocation oracles. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordAppend
 AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaPairFind
 AguaLArenaWordInternOutcome AguaLArenaLevelInternOutcome AguaLArenaPairLevelInternOutcome
 AguaLArenaLevelGraph AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjection.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordAppend
 AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaPairFind
 AguaLArenaWordInternOutcome AguaLArenaLevelInternOutcome AguaLArenaPairLevelInternOutcome
 AguaLArenaLevelGraph AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternCapacity.

Definition ProbeCapacity A D k (eq:A->A->bool) (p s:table A(handle k)D)
 (on:bool) key cap :=
 match find eq p key with
 |Some _=>True
 |None=>if on then match find eq s key with
   |Some _=>True|None=>Z.of_nat(List.length(nodes s))<cap end
   else Z.of_nat(List.length(nodes p))<cap
 end.

Lemma pushed_tier_capacity A D k schema eq R hash KP m t tb key dd h :
 TierRelation A D k schema eq R hash KP m t(push eq tb key dd h) ->
 Z.of_nat(List.length(nodes tb))<nodeCapacity schema.
Proof.
 intros[_[Cap _]];cbn[push nodes]in Cap;rewrite app_length in Cap.
 cbn[List.length]in Cap;rewrite Nat2Z.inj_add in Cap;cbn in Cap;lia.
Qed.

Theorem word_outcome_capacity D k schema pb sb key dd m on p s value mf :
 WordInternOutcome D k schema pb sb key dd m on p s value mf ->
 ProbeCapacity word D k eqb p s on key(nodeCapacity schema).
Proof.
 intro Outcome;unfold ProbeCapacity.
 destruct Outcome as[Hit|[Hit|[Push|Push]]].
 - destruct Hit as[i[Value[Found Memory]]];rewrite Found;exact I.
 - destruct Hit as[Miss[On[i[Value[Found Memory]]]]];rewrite Miss,On,Found;exact I.
 - destruct Push as[Miss[On[Value Updated]]];rewrite Miss,On.
   destruct Updated as[_[_[Tier _]]];eapply pushed_tier_capacity;exact Tier.
 - destruct Push as[Miss[On[MissS[Value Updated]]]];rewrite Miss,On,MissS.
   destruct Updated as[_[_[_[Tier _]]]];eapply pushed_tier_capacity;exact Tier.
Qed.

Theorem level_outcome_capacity k schema col pb sb key dd m on p s value mf :
 LevelInternOutcome k schema col pb sb key dd m on p s value mf ->
 ProbeCapacity word word k eqb p s on key(nodeCapacity schema).
Proof.
 intro Outcome;unfold ProbeCapacity.
 destruct Outcome as[Hit|[Hit|[Push|Push]]].
 - destruct Hit as[i[Value[Found Memory]]];rewrite Found;exact I.
 - destruct Hit as[Miss[On[i[Value[Found Memory]]]]];rewrite Miss,On,Found;exact I.
 - destruct Push as[Miss[On[Value[Updated Columns]]]];rewrite Miss,On.
   destruct Updated as[_[_[Tier _]]];eapply pushed_tier_capacity;exact Tier.
 - destruct Push as[Miss[On[MissS[Value[Updated Columns]]]]];rewrite Miss,On,MissS.
   destruct Updated as[_[_[_[Tier _]]]];eapply pushed_tier_capacity;exact Tier.
Qed.

Theorem pair_outcome_capacity k schema col pb sb key dd m on p s value mf :
 PairLevelInternOutcome k schema col pb sb key dd m on p s value mf ->
 ProbeCapacity(word*word)word k pairEq p s on key(nodeCapacity schema).
Proof.
 intro Outcome;unfold ProbeCapacity.
 destruct Outcome as[Hit|[Hit|[Push|Push]]].
 - destruct Hit as[i[Value[Found Memory]]];rewrite Found;exact I.
 - destruct Hit as[Miss[On[i[Value[Found Memory]]]]];rewrite Miss,On,Found;exact I.
 - destruct Push as[Miss[On[Value[Updated Columns]]]];rewrite Miss,On.
   destruct Updated as[_[_[Tier _]]];eapply pushed_tier_capacity;exact Tier.
 - destruct Push as[Miss[On[MissS[Value[Updated Columns]]]]];rewrite Miss,On,MissS.
   destruct Updated as[_[_[_[Tier _]]]];eapply pushed_tier_capacity;exact Tier.
Qed.

Definition LevelProjectionCapacity st v :=
 match levelRowsFind(lTablesWords(lPers st))(lNodeWords v) with
 |Some _=>True
 |None=>if lScratchOn st then
   match levelRowsFind(lTablesWords(lScr st))(lNodeWords v) with
   |Some _=>True
   |None=>Z.of_nat(levelRowsSize(lTablesWords(lScr st))(lNodeWords v))<levelIndexCap end
   else Z.of_nat(levelRowsSize(lTablesWords(lPers st))(lNodeWords v))<levelIndexCap
 end.

Theorem projected_capacity st v : LevelProjectionCapacity st v -> LInternCapacity st v.
Proof.
 unfold LevelProjectionCapacity;rewrite !level_find_projection,!level_size_projection.
 unfold LInternCapacity,lStoreFind,lStoreCapOK,lSelected.
 destruct(lTableFind(lPers st)v);[intros _ Bad;discriminate|].
 destruct(lScratchOn st);[destruct(lTableFind(lScr st)v)|];
 try(intros _ Bad;discriminate);intros Cap _;exact Cap.
Qed.

Theorem param_outcome_typed_capacity st n pb sb dd m value mf :
 WordInternOutcome word LevelKind(constructorSchema CParam)pb sb(encode n)dd m(lScratchOn st)
  (paramRows(lTablesWords(lPers st)))(paramRows(lTablesWords(lScr st)))value mf ->
 LInternCapacity st(LParamView n).
Proof.
 intro Outcome;apply projected_capacity.
 exact(word_outcome_capacity word LevelKind(constructorSchema CParam)pb sb(encode n)dd m
  (lScratchOn st)_ _ value mf Outcome).
Qed.

Theorem succ_outcome_typed_capacity st u pb sb dd m value mf :
 LevelInternOutcome LevelKind(constructorSchema CSucc)55 pb sb(encode u)dd m(lScratchOn st)
  (succRows(lTablesWords(lPers st)))(succRows(lTablesWords(lScr st)))value mf ->
 LInternCapacity st(LSuccView u).
Proof.
 intro Outcome;apply projected_capacity.
 exact(level_outcome_capacity LevelKind(constructorSchema CSucc)55 pb sb(encode u)dd m
  (lScratchOn st)_ _ value mf Outcome).
Qed.

Theorem max_outcome_typed_capacity st u v pb sb dd m value mf :
 PairLevelInternOutcome LevelKind(constructorSchema CMax)56 pb sb(encode u,encode v)dd m(lScratchOn st)
  (maxRows(lTablesWords(lPers st)))(maxRows(lTablesWords(lScr st)))value mf ->
 LInternCapacity st(LMaxView u v).
Proof.
 intro Outcome;apply projected_capacity.
 exact(pair_outcome_capacity LevelKind(constructorSchema CMax)56 pb sb(encode u,encode v)dd m
  (lScratchOn st)_ _ value mf Outcome).
Qed.

Theorem imax_outcome_typed_capacity st u v pb sb dd m value mf :
 PairLevelInternOutcome LevelKind(constructorSchema CIMax)57 pb sb(encode u,encode v)dd m(lScratchOn st)
  (imaxRows(lTablesWords(lPers st)))(imaxRows(lTablesWords(lScr st)))value mf ->
 LInternCapacity st(LIMaxView u v).
Proof.
 intro Outcome;apply projected_capacity.
 exact(pair_outcome_capacity LevelKind(constructorSchema CIMax)57 pb sb(encode u,encode v)dd m
  (lScratchOn st)_ _ value mf Outcome).
Qed.

End AguaLTypedLevelInternCapacity.
Print Assumptions AguaLTypedLevelInternCapacity.word_outcome_capacity.
Print Assumptions AguaLTypedLevelInternCapacity.succ_outcome_typed_capacity.
Print Assumptions AguaLTypedLevelInternCapacity.max_outcome_typed_capacity.
Print Assumptions AguaLTypedLevelInternCapacity.imax_outcome_typed_capacity.
