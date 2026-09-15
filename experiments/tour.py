import html
import subprocess
import difflib
import argparse
import os
import sys

# Rutas ancladas al script (no al directorio desde donde se invoca).
# Asi el mismo comando funciona igual desde compiler/, desde experiments/ o
# desde la raiz del repo: las rutas relativas al CWD son fragiles.
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)                      # raiz del repo
HTML_DIR = os.path.join(HERE, "html")
DEFAULT_COMPILER = os.path.join(ROOT, "compiler", "jasminc")

# Lista de flags de depuración en orden de compilación de Jasmin
FLAGS = [
    "-prmassert",
    "-pwintword",
    "-prename",
    "-parraycopy",
    "-paddarrinit",
    "-plowerspill",
    "-pinline",
    "-punroll",
    "-prmfunc",
    "-psplitting",
    "-prenaming",
    "-prmphi",
    "-prenamingd",
    "-prmarrinit",
    "-pmakeref",
    "-parrexp",
    "-psplitting",
    "-prmglobals",
    "-ploadconst",
    "-plowering",
    "-ppropagate",
    "-pslhlowering",
    "-ploweraddr",
    "-prmreturn",
    "-prallocd",
    "-plinear",
    "-pstackzero",
    "-ptunnel",
    "-pasm"
]

def run_compiler(flag, source_file, compiler_path):
    try:
        result = subprocess.run(
            [compiler_path, source_file, flag],
            capture_output=True,
            text=True,
            check=True
        )
        # OJO: una fase puede fallar sin que el proceso devuelva un codigo de
        # error (el frontend imprime el diagnostico y sigue). Por eso si no hay
        # stdout pero si stderr, tratamos el stderr como el contenido del paso,
        # para que el fallo quede visible en el reporte y no como un paso vacio.
        if not result.stdout.strip() and result.stderr.strip():
            return f"Error running {flag}:\n{result.stderr}"
        return result.stdout
    except subprocess.CalledProcessError as e:
        return f"Error running {flag}:\n{e.stderr}"
    except FileNotFoundError:
        return (f"Error running {flag}:\n"
                f"no se encontro el compilador en '{compiler_path}'.\n"
                f"Compilalo primero (cd compiler && make) o pasa la ruta con -c.")

def generate_html_diff_report(source_file, compiler_path, output_html):
    steps = []
    
    print(f"Compilando y analizando pasos para: {source_file}...")
    for flag in FLAGS:
        content = run_compiler(flag, source_file, compiler_path)
        steps.append((flag, content))
        
    html_content = """<!DOCTYPE html>
<html lang="es">
<head>
    <meta charset="UTF-8">
    <title>Jasmin Compiler Pass-by-Pass Diff</title>
    <style>
        body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif; margin: 0; padding: 20px; background: #f4f6f9; color: #333; }
        h1 { text-align: center; color: #111; }
        .step-container { background: #fff; border-radius: 8px; box-shadow: 0 2px 4px rgba(0,0,0,0.1); margin-bottom: 30px; padding: 20px; }
        h2 { border-bottom: 2px solid #eaeaea; padding-bottom: 8px; color: #0366d6; font-size: 1.2rem; }
        pre { background: #f6f8fa; padding: 15px; border-radius: 6px; overflow-x: auto; font-family: SFMono-Regular, Consolas, "Liberation Mono", Menlo, monospace; font-size: 0.9rem; line-height: 1.45; margin: 0; }
        table.diff { width: 100%; border-collapse: collapse; font-family: monospace; font-size: 0.85rem; }
        table.diff td { padding: 2px 5px; vertical-align: top; }
        .diff_header { background-color: #f1f8ff; text-align: right; width: 3em; color: #73c991; }
        .diff_next { background-color: #fafbfc; }
        .diff_add { background-color: #e6ffed; }
        .diff_chg { background-color: #fffbdd; }
        .diff_sub { background-color: #ffeef0; }
    </style>
</head>
<body>
    <h1>Evolución de Compilación Jasmin (Pass by Pass)</h1>
    <div style="text-align: center; margin-bottom: 20px; color: #666;">Archivo analizado: <code>""" + html.escape(source_file) + """</code></div>
"""

    prev_content = ""
    for i, (flag, content) in enumerate(steps):
        if i == 0:
            diff_html = f"<pre>{html.escape(content)}</pre>"
        else:
            d = difflib.HtmlDiff()
            diff_html = d.make_table(
                prev_content.splitlines(),
                content.splitlines(),
                fromdesc=f"Paso previo",
                todesc=f"Paso: {flag}",
                context=True,
                numlines=3
            )
            
        html_content += f"""
        <div class="step-container">
            <h2>Paso {i+1}: <code>{html.escape(flag)}</code></h2>
            {diff_html}
        </div>
        """
        prev_content = content

    html_content += """
</body>
</html>
"""

    with open(output_html, "w", encoding="utf-8") as f:
        f.write(html_content)
    
    print(f"¡Reporte generado con éxito en: {output_html}!")

def default_output(source_file):
    """Deriva el nombre del HTML del nombre del .jazz de entrada, para que
    cada reporte quede trazable a su fuente (diff_fases_<programa>.html).
    Evita el problema de tener reportes sin saber de que programa salieron.
    """
    base = os.path.splitext(os.path.basename(source_file))[0]
    return os.path.join(HTML_DIR, f"diff_fases_{base}.html")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Genera un reporte HTML con los diffs paso a paso del compilador Jasmin.")
    parser.add_argument("source", help="Ruta al archivo .jazz a compilar")
    parser.add_argument("-c", "--compiler", default=DEFAULT_COMPILER,
                        help=f"Ruta al binario del compilador (por defecto: {DEFAULT_COMPILER})")
    parser.add_argument("-o", "--output", default=None,
                        help="Nombre del archivo HTML de salida "
                             "(por defecto: html/diff_fases_<nombre del programa>.html)")

    args = parser.parse_args()
    out = args.output if args.output else default_output(args.source)
    # El directorio de salida puede no existir (p.ej. en un clone limpio).
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    generate_html_diff_report(args.source, args.compiler, out)