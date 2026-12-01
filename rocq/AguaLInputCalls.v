(** The checked ROM specialization closes every recursive call and excludes
    byte-array writes; all other original statement forms remain supported. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLInputSpecialization AguaLInputEquality.
Import ListNotations AguaL AguaLInputSpecialization AguaLInputEquality.
Unset Implicit Arguments.
Module AguaLInputCalls.
Definition inputAllowed names name:=existsb(String.eqb name)names.
Fixpoint inputCommandSafe names command:=match command with
 |St8 _ _ _=>false|Seq a b|Ite _ a b=>inputCommandSafe names a&&inputCommandSafe names b
 |While _ c=>inputCommandSafe names c|Call _ name _=>inputAllowed names name|_=>true end.
Definition InputClosed input data rename names source target:=forall name,In name names->exists fd,
 lookup source name=Some fd/\lookup target(rename name)=Some(specializeFunction input data rename fd)/\inputCommandSafe names(body fd)=true.
Definition inputFunctionCheck input data rename names source target name:=match lookup source name,lookup target(rename name)with
 |Some fd,Some actual=>functionEq(specializeFunction input data rename fd)actual&&inputCommandSafe names(body fd)
 |_,_=>false end.
Definition inputProgramCheck input data rename names source target:=forallb(inputFunctionCheck input data rename names source target)names.
Theorem input_allowed_member names name:inputAllowed names name=true->In name names.
Proof. unfold inputAllowed;rewrite existsb_exists;intros[value[Member Same]];apply String.eqb_eq in Same;subst;exact Member. Qed.
Theorem input_program_closed input data rename names source target:
 inputProgramCheck input data rename names source target=true->InputClosed input data rename names source target.
Proof.
 intros Checked name Member;unfold inputProgramCheck in Checked;apply forallb_forall with(x:=name)in Checked;[|exact Member].
 unfold inputFunctionCheck in Checked;destruct(lookup source name)as[fd|]eqn:Source;[|discriminate].
 destruct(lookup target(rename name))as[actual|]eqn:Target;[|discriminate].
 apply andb_true_iff in Checked as[Same Safe];apply function_equal in Same;subst actual.
 exists fd;split;[reflexivity|split;[reflexivity|exact Safe]].
Qed.
End AguaLInputCalls.
Print Assumptions AguaLInputCalls.input_program_closed.
