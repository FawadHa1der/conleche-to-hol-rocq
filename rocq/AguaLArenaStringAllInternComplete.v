(** Complete actual string intern body: the real pool hashing call supplies
    the fingerprint used by every persistent/scratch lookup and insertion branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameStringRelation
  AguaLArenaNamePoolBytes AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
  AguaLArenaStringInternCode AguaLArenaStringInternHash AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringAllInternSemantic.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameStringRelation
  AguaLArenaNamePoolBytes AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
  AguaLArenaStringInternCode AguaLArenaStringInternHash AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringAllInternSemantic.
Unset Implicit Arguments.
Module AguaLArenaStringAllInternComplete.
Local Opaque U W.
Theorem string_all_intern_semantic graph parent p fuel hashName findName matchName eqName pushName pb sb s on r final :
  NameStores graph (heap s) -> NameDenotes graph (locals s 0) parent ->
  WordBases (constructorSchema CStr) pb sb ->
  nameScratchOpen graph=on ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) ->
  lookup p pushName=Some completeStringPush ->
  step p (exec p fuel) (stringInternBody hashName findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ StringStoresPost graph parent (namePoolBytes (heap s) (locals s 1) (locals s 2)) value (heap final).
Proof.
  intros All Parent Bases Mode Hash Eq Match Find Push Run; cbn [stringInternBody step] in Run.
  destruct (step p (exec p fuel) (stringInternHash hashName) s) as [[signal mid]|err] eqn:H;
    cbn [bind] in Run; [|discriminate].
  destruct (string_intern_hash p hashName fuel s signal mid Hash H) as [Signal Output]; subst signal mid.
  cbn [bind] in Run.
  exact (string_all_intern_tail_semantic graph parent p fuel findName matchName eqName pushName pb sb
    (stringInternHashState s) on r final All Parent Bases Mode eq_refl Eq Match Find Push Run).
Qed.
Print Assumptions string_all_intern_semantic.
End AguaLArenaStringAllInternComplete.
