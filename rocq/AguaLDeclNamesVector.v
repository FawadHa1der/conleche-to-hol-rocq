(** A complete installed inductive pointer vector supplies the name sequence
    needed by the original membership scan and its first-record key read. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontInductiveInstallMap AguaLDeclPermanentName AguaLDeclNameSequence AguaLDeclDeclaresRows.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontInductiveInstallMap AguaLDeclPermanentName AguaLDeclNameSequence AguaLDeclDeclaresRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclNamesVector.
Lemma decl_zero_add value:add(W 0)value=value.
Proof. unfold add;change(W(0+U value)=value);rewrite Z.add_0_l;apply W_U. Qed.
Theorem info_vector_names_sequence levels m lower base infos:
 PermanentInfoVector levels m lower base infos->DeclNameSequence m base(W 0)(map ci_name infos).
Proof.
 intro Vector;apply decl_name_sequence_vector;intros offset name Found.
 rewrite nth_error_map in Found;destruct(nth_error infos offset)as[info|]eqn:Info;[|discriminate].
 injection Found as Same;subst name;rewrite decl_zero_add.
 destruct(Vector offset info Info)as(q & Pointer & Meaning);rewrite Pointer;exact(permanent_info_name levels m lower q info Meaning).
Qed.
Theorem info_vector_declares graph levels m lower base infos key name:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 PermanentInfoVector levels m lower base infos->
 declDeclaresRows(List.length infos)m base key(W 0)=Syntax.Name_mem name(map ci_name infos).
Proof.
 intros Stores Closed Key Vector;replace(List.length infos)with(List.length(map ci_name infos))by(apply map_length).
 apply(decl_names_source graph);try assumption;exact(info_vector_names_sequence levels m lower base infos Vector).
Qed.
Theorem info_vector_first_name levels m lower base info rest:
 PermanentInfoVector levels m lower base(info::rest)->
 FrontNameMeaning m(readWord m(tier0 68)(add(readWord m(tier0 68)base)(W 1)))(ci_name info).
Proof.
 intro Vector;destruct(Vector 0%nat info eq_refl)as(q & Pointer & Meaning).
 change(W(Z.of_nat 0))with(W 0)in Pointer;rewrite add_zero in Pointer;rewrite Pointer.
 exact(permanent_info_name levels m lower q info Meaning).
Qed.
End AguaLDeclNamesVector.
Print Assumptions AguaLDeclNamesVector.info_vector_declares.
