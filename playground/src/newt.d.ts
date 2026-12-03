export interface Location { uri: string; range: Range; }
export interface Position { line: number; character: number; }
export interface Range { start: Position; end: Position; }
export interface HoverResult { info: string; location: Location; }
export interface TextEdit { range: Range; newText: string; }
export type DiagnosticSeverity = 1 | 2 | 3 | 4
export interface DiagnosticRelatedInformation { location: Location; message: string; }
export interface Diagnostic {
  range: Range
  message: string
  severity?: DiagnosticSeverity
  source?: string
  // we don't emit this yet, but I think we will
  relatedInformation?: DiagnosticRelatedInformation[]
}

export interface WorkspaceEdit {
  changes?: {
    [uri: string]: TextEdit[];
  }
}

export interface CodeAction {
  title: string;
  edit?: WorkspaceEdit;
}

export interface BuildResult {
  diags: Diagnostic[]
  output: string
}

export interface Token {
  line: number
  char: number
  length: number
  type: number
  modifier: number
}

export function LSP_updateFile(name: string, content: string): any;
export function LSP_checkFile(name: string): Diagnostic[];
export function LSP_hoverInfo(name: string, row: number, col: number): HoverResult | boolean | null;
export function LSP_codeActionInfo(name: string, row: number, col: number): CodeAction[] | null;
export function LSP_compileJS(name: string): string;
export function LSP_compileToScheme(name: string): string;
export function LSP_completions(name: string, row: number, col: number): Completion[] | null;
export function LSP_lspRename(uri: string, row: number, col: number, newName: string): WorkspaceEdit | null
export function LSP_prepareRename(uri: string, row: number, col: number): Range | null
export function LSP_semanticTokens(uri: string): Token[]

