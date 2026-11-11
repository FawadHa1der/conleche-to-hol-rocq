(** Transfer the actual class-field checks from their original openers
    to the generated rule's openers. Only annotations may differ; the
    depth relocation is explicit and all K53 callbacks keep their inputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts
  CallSubstitutionSyntax CallDepthMove CallErasedSyntax CallK53Move CallK53Erasure.
Import ListNotations.
Unset Implicit Arguments.
Module CallOpenerTransport.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Definition Vars d xs:=forall j x,nth_error xs j=Some x->exists ty,x=EFVar(d+j)ty.
Lemma list_ext:forall A(xs ys:list A),length xs=length ys->
  (forall j x y,nth_error xs j=Some x->nth_error ys j=Some y->x=y)->xs=ys.
Proof.
  intros A xs;induction xs;intros[|y ys]size equal;try discriminate;[reflexivity|].
  f_equal;[exact(equal 0 a y eq_refl eq_refl)|apply IHxs;[cbn[length]in size;lia|intros j x y';exact(equal(S j)x y')]].
Qed.
Theorem openers:forall old new xs ys,Vars old xs->Vars new ys->length xs=length ys->
  map eraseFVarTys(map(CallDepthMove.move old new)xs)=map eraseFVarTys ys.
Proof.
  intros old new xs ys left right size;apply list_ext;[rewrite !length_map;exact size|].
  intros j a b selected selected';rewrite !nth_error_map in selected;rewrite nth_error_map in selected'.
  destruct(nth_error xs j)as[x|]eqn:ix;try discriminate;destruct(nth_error ys j)as[y|]eqn:iy;try discriminate.
  destruct(left j x ix)as[tx ->];destruct(right j y iy)as[ty ->].
  inversion selected;inversion selected';subst a b;cbn[CallDepthMove.move].
  assert((old+j<?old)=false)by(apply Nat.ltb_ge;lia);rewrite H;replace(old+j-old+new)with(new+j)by lia;reflexivity.
Qed.
Theorem domains:forall e old new xs ys es,
  fvarRange e<=old->Vars old xs->Vars new ys->length xs=length ys->
  targetPiDomsWith xs e=Some es->exists fs,targetPiDomsWith ys e=Some fs /\
    map eraseFVarTys(map(CallDepthMove.move old new)es)=map eraseFVarTys fs.
Proof.
  intros e old new xs ys es scope left right size run.
  pose proof(CallDepthMove.domains _ _ _ run old new)as moved;rewrite CallDepthMove.self in moved by exact scope.
  exact(CallErasedSyntax.domains_related _ _ _ _(openers old new xs ys left right size)(erased_refl e)_ moved).
Qed.
Theorem selected:forall e old new xs ys es fs i field,
  fvarRange e<=old->Vars old xs->Vars new ys->length xs=length ys->
  targetPiDomsWith xs e=Some es->targetPiDomsWith ys e=Some fs->nth_error es i=Some field->
  exists field',nth_error fs i=Some field' /\ErasedEq(CallDepthMove.move old new field)field'.
Proof.
  intros e old new xs ys es fs i field scope left right size run run' item.
  destruct(domains e old new xs ys es scope left right size run)as[fs'[out equal]];rewrite run' in out;inversion out;subst fs'.
  pose proof(f_equal(fun zs=>nth_error zs i)equal)as atIndex;cbn beta in atIndex;rewrite !nth_error_map,item in atIndex.
  destruct(nth_error fs i)as[field'|]eqn:found;try discriminate;injection atIndex as tied.
  exists field';split;[reflexivity|exact tied].
Qed.
Theorem checked:forall ops env p tys mc tele major e old new xs ys es fs i field,
  fvarRange e<=old->Vars old xs->Vars new ys->length xs=length ys->length(majorOpeners mc)<=old->
  targetPiDomsWith xs e=Some es->targetPiDomsWith ys e=Some fs->nth_error es i=Some field->
  targetK53 ops env p tys mc tele major field=ret true->exists field',nth_error fs i=Some field' /\
  targetK53 ops env p tys mc(map(CallDepthMove.move old new)tele)(CallDepthMove.move old new major)field'=ret true.
Proof.
  intros ops env p tys mc tele major e old new xs ys es fs i field scope left right size params run run' item accepted.
  destruct(selected e old new xs ys es fs i field scope left right size run run' item)as[field'[found equal]].
  exists field';split;[exact found|].
  eapply CallK53Erasure.checked;[exact(CallK53Move.checked _ _ _ _ _ _ _ _ accepted old new params)|reflexivity|reflexivity|exact equal].
Qed.
Theorem from_openings:forall ops env p tys mc tele major walked declared old new n xs tail ys rest es fs i field,
  fvarRange walked<=old->length(majorOpeners mc)<=old->
  openPisAtFvars n walked old=Some(xs,tail)->openPisAtFvars n declared new=Some(ys,rest)->
  targetPiDomsWith xs walked=Some es->targetPiDomsWith ys walked=Some fs->nth_error es i=Some field->
  targetK53 ops env p tys mc tele major field=ret true->exists field',nth_error fs i=Some field' /\
  targetK53 ops env p tys mc(map(CallDepthMove.move old new)tele)(CallDepthMove.move old new major)field'=ret true.
Proof.
  intros ops env p tys mc tele major walked declared old new n xs tail ys rest es fs i field scope params opened opened' run run' item accepted.
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[count vars].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened')as[count' vars'].
  eapply checked;[exact scope|exact vars|exact vars'|lia|exact params|exact run|exact run'|exact item|exact accepted].
Qed.
End CallOpenerTransport.
Print Assumptions CallOpenerTransport.from_openings.
