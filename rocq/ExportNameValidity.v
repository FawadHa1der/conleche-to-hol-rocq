(** Reconstructed name tables retain valid UTF8 components. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ScanDisplayStrings ScanAllStringValidity ScanFastDisplayValidity DisplayName.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportNameValidity.
Fixpoint validName n:Prop:=match n with
 |NAnon=>True|NStr p s=>validName p /\ Scan.validUTF8 s=true|NNum p _=>validName p end.
Definition validTable(t:list(nat*Name)):=Forall(fun item=>validName(snd item))t.
Definition validState st:=validTable(st_names st).
Lemma lookup_valid table index value:validTable table->table_get table index=Some value->validName value.
Proof.
 intros Valid;induction Valid as[|[key entry]rest Head Tail IH];[discriminate|].
 cbn[table_get];destruct(key=?index);intro H;[inversion H;subst;exact Head|apply IH;assumption].
Qed.
Theorem initial:validState StateD_init.
Proof. constructor;[exact I|constructor]. Qed.
Lemma state_lookup st index value:validState st->
 ExportC.name(ExportC.stateLk st)index=inr value->validName value.
Proof.
 intros Valid;change(ExportC.lookup ExportC.Names(st_names st)index=inr value->validName value).
 unfold ExportC.lookup.
 destruct(table_get(st_names st)index)eqn:Found;intro H;[inversion H;subst|discriminate].
 eapply lookup_valid;[exact Valid|exact Found].
Qed.
Lemma name_value st r value:validState st->ScanDisplayStrings.name r->
 ExportC.nameOf(ExportC.stateLk st)r=inr value->validName value.
Proof.
 intros State Record;destruct r as[pre s|pre k];unfold ExportC.nameOf.
 all:destruct(ExportC.name(ExportC.stateLk st)pre)as[error|prefix]eqn:Found;[discriminate|].
 all:intro H;inversion H;subst;pose proof(state_lookup st pre prefix State Found)as Prefix.
 - split;assumption.
 - assumption.
Qed.
Theorem apply_line st record next:validState st->ScanAllStringValidity.record record->
 ExportC.applyLine st record=inr next->validState next.
Proof.
 intros State Record;destruct record as[i r|i r|i r|r| |];unfold ExportC.applyLine.
 - destruct(ExportC.nameOf(ExportC.stateLk st)r)as[error|value]eqn:Read;[discriminate|].
   cbn[ExportC.bind];destruct(ExportC.fresh ExportC.Names(st_names st)i);[discriminate|].
   intro H;inversion H;subst;constructor;[eapply name_value;eauto|exact State].
 - destruct(ExportC.fresh ExportC.Levels(st_levels st)i);[discriminate|];cbn[ExportC.bind].
   destruct(ExportC.levelOf(ExportC.stateLk st)r);intro H;inversion H;subst;assumption.
 - destruct(ExportC.fresh ExportC.Expressions(st_exprs st)i);[discriminate|];cbn[ExportC.bind].
   destruct(ExportC.exprOf(ExportC.stateLk st)r);intro H;inversion H;subst;assumption.
 - destruct(ExportC.declOf(ExportC.stateLk st)r);intro H;inversion H;subst;assumption.
 - intro H;inversion H;subst;assumption.
 - intro H;inversion H;subst;assumption.
Qed.
Theorem parsed_lines lines st next:validState st->ExportC.parseLines st lines=inr next->validState next.
Proof.
 revert st;induction lines as[|input lines IH];intros st State;[intro H;inversion H;subst;assumption|].
 cbn[ExportC.parseLines];destruct(Scan.scanRecord input)as[record rest|tag rest]eqn:Read;[|discriminate].
 destruct(ExportC.applyLine st record)as[error|st']eqn:Applied;[discriminate|].
 cbn[ExportC.bind];apply IH;eapply apply_line;[exact State| |exact Applied].
 pose proof(ScanAllStringValidity.scanRecord input)as Valid;rewrite Read in Valid;exact Valid.
Qed.
Theorem parsed_bytes bytes next:ExportC.parseBytes bytes=inr next->validState next.
Proof. unfold ExportC.parseBytes;apply parsed_lines;apply initial. Qed.
Theorem string_component prefix bytes:validName(NStr prefix bytes)->exists chars,
 Scan.decodeUTF8 bytes=Some chars /\ DisplayName.characters bytes=chars.
Proof. intros[_ Valid];apply ScanFastDisplayValidity.decode_valid;assumption. Qed.
End ExportNameValidity.
Print Assumptions ExportNameValidity.parsed_bytes.
Print Assumptions ExportNameValidity.string_component.
