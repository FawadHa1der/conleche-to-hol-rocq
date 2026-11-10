(* Whole-table state carried through the exact uniform block pass. *)
open Con_leche;;
open Source_block_shape;;
open Source_nest_records;;
open Source_class_read;;
open Source_class_records;;
open Source_table_records;;
let source_block_pass_INDUCT,source_block_pass_RECURSION=define_type
 "source_block_pass = SourceBlockPass source_full_env (constant_val list) source_block_shape (((constant_val#num)list)list) (((klevel list)list)list) (((source_nest_kind list)list)list) ((kexpr list)list) (kexpr list) source_class_read (source_target_major list) (source_nest_ctor_nf list)";;
let SOURCE_PASS_ENV = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passEnv(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x0`;;
let SOURCE_PASS_FORMERS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passFormers(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x1`;;
let SOURCE_PASS_SHAPE = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passShape(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x2`;;
let SOURCE_PASS_CTORS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passCtors(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x3`;;
let SOURCE_PASS_SORTS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passSorts(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x4`;;
let SOURCE_PASS_KINDS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passKinds(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x5`;;
let SOURCE_PASS_NORMALS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passNormals(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x6`;;
let SOURCE_PASS_PARAMS = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passParams(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x7`;;
let SOURCE_PASS_READING = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passReading(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x8`;;
let SOURCE_PASS_CLASSES = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passClasses(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x9`;;
let SOURCE_PASS_TABLE = new_recursive_definition source_block_pass_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. source_passTable(SourceBlockPass x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)=x10`;;
let SOURCE_BLOCK_PASS_REBUILD = prove
 (`!q. SourceBlockPass(source_passEnv q)(source_passFormers q)(source_passShape q)(source_passCtors q)(source_passSorts q)(source_passKinds q)(source_passNormals q)(source_passParams q)(source_passReading q)(source_passClasses q)(source_passTable q)=q`,
  MATCH_MP_TAC source_block_pass_INDUCT THEN REWRITE_TAC[SOURCE_PASS_ENV;SOURCE_PASS_FORMERS;SOURCE_PASS_SHAPE;SOURCE_PASS_CTORS;SOURCE_PASS_SORTS;SOURCE_PASS_KINDS;SOURCE_PASS_NORMALS;SOURCE_PASS_PARAMS;SOURCE_PASS_READING;SOURCE_PASS_CLASSES;SOURCE_PASS_TABLE]);;
let source_block_pass_records_theorems=["SOURCE_BLOCK_PASS_REBUILD",SOURCE_BLOCK_PASS_REBUILD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PASS RECORDS VERIFIED] %s\n%!" name)source_block_pass_records_theorems;;
