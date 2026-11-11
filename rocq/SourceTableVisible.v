(** A visible field entry supplies visibility of every field in the same
    selected table. This includes dependency projections in generated
    bodies; their lookups do not require additional table assumptions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceTableVisible.
Theorem fields:forall env name i entry,Env_findProj env name i=Some entry->forall j,
  j<pe_numFields entry->exists other,Env_findProj env name j=Some other.
Proof.
  intros env name i entry he j hj;unfold Env_findProj in he|-*.
  destruct(Env_findTable env name)as[tbl|]eqn:ht;[|discriminate].
  destruct(i<?pt_numFields tbl);[|discriminate];inversion he;subst entry.
  cbn[ProjTable_entry pe_numFields]in hj.
  assert(hb:(j<?pt_numFields tbl)=true)by(apply Nat.ltb_lt;exact hj).
  rewrite hb;exists(ProjTable_entry tbl j);reflexivity.
Qed.
End SourceTableVisible.
Print Assumptions SourceTableVisible.fields.
