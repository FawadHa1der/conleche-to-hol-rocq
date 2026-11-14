(** Source slotIs, slotTablesIs, slotsOk and commitOk. Pointer-first equality
    has the same lawful Boolean observation as structural equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality SourceDeferredBase.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredSlots.
Definition table_eq_dec:forall a b:ProjTable,{a=b}+{a<>b}.
Proof.
 decide equality;auto using name_eq_dec,level_eq_dec,Nat.eq_dec;
 apply list_eq_dec;auto using name_eq_dec,expr_eq_dec,level_eq_dec.
Defined.
Definition tablesEq(a b:list ProjTable):=if list_eq_dec table_eq_dec a b then true else false.
Lemma tables_eq a b:tablesEq a b=true<->a=b.
Proof. unfold tablesEq;destruct(list_eq_dec table_eq_dec a b);intuition discriminate. Qed.
Definition slotIs slots k j ci:=match slotGet slots k j with None=>false|Some ci'=>ci_eqb ci' ci end.
Definition slotTablesIs slots k Q:=match slotTables slots k with None=>false|Some Q'=>tablesEq Q' Q end.
Lemma slot_is slots k j ci:slotIs slots k j ci=true<->slotGet slots k j=Some ci.
Proof.
 unfold slotIs;destruct(slotGet slots k j)as[ci'|];[rewrite ci_eqb_true;split;congruence|split;discriminate].
Qed.
Lemma slot_tables_is slots k Q:slotTablesIs slots k Q=true<->slotTables slots k=Some Q.
Proof.
 unfold slotTablesIs;destruct(slotTables slots k)as[Q'|];[rewrite tables_eq;split;congruence|split;discriminate].
Qed.
Definition slotOk hash B slots Q v ci:=match baseGet hash B(ci_name ci)with
 |None=>false|Some(c,(k,j))=>(c=?v)&&slotIs slots k j ci&&slotTablesIs slots k Q end.
Theorem slot_ok hash B slots Q v ci:slotOk hash B slots Q v ci=true->exists k j,
 baseGet hash B(ci_name ci)=Some(v,(k,j))/\slotGet slots k j=Some ci/\slotTables slots k=Some Q.
Proof.
 unfold slotOk;destruct(baseGet hash B(ci_name ci))as[[c[k j]]|]eqn:Base;[|discriminate].
 rewrite !andb_true_iff,Nat.eqb_eq,slot_is,slot_tables_is;intros[[->Slot]Tables];exists k,j;auto.
Qed.
Fixpoint slotsOk hash B slots Q v L:=match L with
 |[]=>true|ci::rest=>slotOk hash B slots Q v ci&&slotsOk hash B slots Q(Datatypes.S v)rest end.
Definition commitOk hash B slots v L Q:=slotsOk hash B slots Q v L&&
 forallb(fun t=>existsb(fun ci=>Name_eqb(ci_name ci)(pt_structName t))L)Q.
Theorem slots_at hash B slots Q L:forall v i ci,slotsOk hash B slots Q v L=true->nth_error L i=Some ci->
 exists k j,baseGet hash B(ci_name ci)=Some(v+i,(k,j))/\slotGet slots k j=Some ci/\slotTables slots k=Some Q.
Proof.
 induction L as[|x L IH];intros v[|i]ci Checked At;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst x;cbn[slotsOk]in Checked;apply andb_true_iff in Checked as[Head Tail].
   rewrite Nat.add_0_r;apply slot_ok;exact Head.
 - cbn[slotsOk]in Checked;apply andb_true_iff in Checked as[Head Tail].
   replace(v+Datatypes.S i)with(Datatypes.S v+i)by lia;apply IH;assumption.
Qed.
Theorem committed hash B slots v L Q:commitOk hash B slots v L Q=true->
 slotsOk hash B slots Q v L=true/\forall t,In t Q->exists ci,In ci L/\ci_name ci=pt_structName t.
Proof.
 unfold commitOk;rewrite andb_true_iff;intros[Slots Tables];split;[exact Slots|].
 intros t Member;apply forallb_forall with(x:=t)in Tables;[|exact Member].
 apply existsb_exists in Tables as[ci[InCi Equal]];apply Name_eqb_eq in Equal;exists ci;auto.
Qed.
End SourceDeferredSlots.
Print Assumptions SourceDeferredSlots.slot_ok.
Print Assumptions SourceDeferredSlots.committed.
