(** The actual large-elimination guard forces every returned class to be
    an own class with at most one constructor whenever the payload is Prop.
    No flat table, class-order identity, or absence-of-auxiliary premise is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceRecursorWitness LargeEliminationGuard ClassMajorFacts ClassOwnMetadata SourceReturnedClassRows SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedSingletonGuard.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem initial:forall ops env p nested params table rd initial cvs block out g pre gens,
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall phi,Level_eval phi(genElim g)<>0->Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  InductiveBlocks.bs_large p=true /\ InductiveBlocks.blockK p=1 /\nested=false /\
  InductiveBlocks.numCtors p<=1 /\Forall(fun m=>exists i,majorMember m=Some i)initial.
Proof.
  intros ops env p nested params table rd initial cvs block out g pre gens facts phi output zero.
  assert(large:InductiveBlocks.bs_large p=true).
  { pose proof(SourceRecursorWitness.level _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as level.
    destruct(InductiveBlocks.bs_large p);[reflexivity|rewrite level in output;contradiction]. }
  pose proof(SourceRecursorWitness.elimination _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as guard.
  rewrite large in guard;cbn[andb]in guard;rewrite negb_involutive in guard.
  destruct(LargeEliminationGuard.allowed _ _ _ guard zero)as[_[size[none count]]].
  apply orb_false_iff in none as[notNested noOutside].
  split;[exact large|split;[exact size|split;[exact notNested|split;[exact count|]]]].
  apply Forall_forall;intros m inside.
  assert(negb(isSome(majorMember m))=false).
  { destruct(negb(isSome(majorMember m)))eqn:test;[|reflexivity].
    assert(existsb(fun m=>negb(isSome(majorMember m)))initial=true)by(apply existsb_exists;exists m;auto);congruence. }
  destruct(majorMember m)as[i|]eqn:selected;[exists i;reflexivity|discriminate].
Qed.
Theorem returned:forall ops env0 env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall phi,Level_eval phi(genElim g)<>0->Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  forall c,c<length out->exists m,majorMember(SourceTargetClasses.major out c)=Some m.
Proof.
  intros ops env0 env p params ctors rd initial nested table cvs block out g pre gens classes facts phi output zero c bound.
  destruct(SourceReturnedSingletonGuard.initial ops env p nested params table rd initial cvs block out g pre gens facts phi output zero)
    as[large[size[notNested[count own]]]].
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[selected[major[inside rest]]]]].
  assert(found:In(majorMember(SourceTargetClasses.major out c))(map majorMember initial)).
  { rewrite <-(ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts));apply in_map;exact inside. }
  apply in_map_iff in found as[entry[equal member]].
  destruct(proj1(Forall_forall _ _)own entry member)as[m memberSelected].
  exists m;congruence.
Qed.
End SourceReturnedSingletonGuard.
Print Assumptions SourceReturnedSingletonGuard.returned.
