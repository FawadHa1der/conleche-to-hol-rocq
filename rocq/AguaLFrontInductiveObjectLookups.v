(** Exact lexical dependencies of original inductive object member parsing. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode.
Import AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectLookups.
Record IndObjectLexicalLookups(p:program):Prop:={
 indObjectNextLookup:lookup p "next_member"=Some(exactNextMember "key_end" "value_at" "key_at");
 indObjectKeyEndLookup:lookup p "key_end"=Some exactKeyEnd;
 indObjectValueAtLookup:lookup p "value_at"=Some(exactValueAt "skip_ws");
 indObjectWhitespaceLookup:lookup p "skip_ws"=Some(exactSkip whitespaceClasses);
 indObjectKeyAtLookup:lookup p "key_at"=Some frontKeyAt;
 indObjectKeyGroups:groupsReady p frontKeyGroups
}.
End AguaLFrontInductiveObjectLookups.
