(** Exact ordered field dispatch and required masks in the staged validators. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontDeclCode.
Import ListNotations AguaLFrontDeclCode.
Open Scope string_scope.
Open Scope Z_scope.
Module AguaLFrontDeclSchemas.
Definition slot key bit:=Field key bit(SlotReader "slot_nat").
Definition boolean key bit:=Field key bit(BoolReader "scan_bool").
Definition naturals key bit:=Field key bit(ListReader "scan_nat_list").
Definition endpoint key bit name:=Field key bit(EndReader name).
Definition axiomFields:=[boolean 26 1;naturals 31 2;slot 34 4;slot 61 8].
Definition defFields:=[naturals 1 1;endpoint 15 2 "scan_hints";naturals 31 4;slot 34 8;
 endpoint 54 16 "scan_string";slot 61 32;slot 65 64].
Definition thmFields:=[naturals 1 1;naturals 31 2;slot 34 4;slot 61 8;slot 65 16].
Definition opaqueFields:=[naturals 1 1;boolean 26 2;naturals 31 4;slot 34 8;slot 61 16;slot 65 32].
Definition quotFields:=[endpoint 28 1 "scan_string";naturals 31 2;slot 34 4;slot 61 8].
Definition indCtorFields:=[slot 8 1;slot 22 2;boolean 26 4;naturals 31 8;slot 34 16;slot 39 32;slot 44 64;slot 61 128].
Definition indRecFields:=[naturals 1 1;boolean 26 2;boolean 27 4;naturals 31 8;slot 34 16;
 slot 40 32;slot 41 64;slot 42 128;slot 44 256;endpoint 53 512 "scan_rules";slot 61 1024].
Definition indTypeFields:=[naturals 1 1;naturals 11 2;boolean 24 4;boolean 25 8;boolean 26 16;
 naturals 31 32;slot 34 64;slot 40 128;slot 43 256;slot 44 512;slot 61 1024].
Definition indDeclFields:=[naturals 1 1;endpoint 11 2 "scan_ind_ctors";boolean 26 4;
 endpoint 50 8 "scan_ind_recs";endpoint 63 16 "scan_ind_types"].
End AguaLFrontDeclSchemas.
