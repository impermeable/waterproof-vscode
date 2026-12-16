import { FileFormat, Message, MessageType } from "../../shared";
import {
  ContainerWidget,
  defaultToMarkdown,
  InitialValues,
  markdown,
  Node,
  TextWidget,
  ThemeStyle,
  WaterproofEditor,
  WaterproofEditorConfig,
  wrapInContainer,
} from "@impermeable/waterproof-editor";
import * as React from "react";
import { createRoot, Root } from "react-dom/client";
import { DynamicComponent } from "@leanprover/infoview";
// TODO: The tactics completions are static, we want them to be dynamic (LSP supplied and/or configurable when the editor is running)
import waterproofTactics from "../../completions/tactics.json";
import leanTactics from "../../completions/tacticsLean.json";
import yalepTactics from "../../completions/tacticsYalep.json";
import rocqTactics from "../../completions/tacticsRocq.json";
import symbols from "../../completions/symbols+lean.json";

// import style sheet and fonts from waterproof-editor
import "@impermeable/waterproof-editor/styles.css";
// import the style sheet mapping waterproof style properties to vscode styles
import "./vscodemapping.css";
import { rocqdocToMarkdown } from "./rocqdoc";
import { tagConfigurationV } from "./vFileConfiguration";
import * as langWp from "@impermeable/codemirror-lang-waterproof";
import * as langVerbose from "@impermeable/codemirror-lang-verbose";
import * as langRocq from "@impermeable/codemirror-lang-rocq";
import { tagConfigurationLean } from "./leanFileConfiguration";
import { LeanSerializer } from "./leanSerializer";
import { versoMarkdownToMarkdown } from "./versoMarkdownSupport";
import { handleEditorMessage } from "./messageHandler";
import { topLevelBlocksLean, vFileParser } from "./document-construction";
import { LeanWidgetManager } from "./WidgetManager";
// import { parse } from "./document-construction/statemachine";

type OwnAnswerState = {
  checked: boolean;
};

class OwnAnswerContainerWidget extends ContainerWidget<OwnAnswerState> {
  protected createView(state: OwnAnswerState, hole: HTMLElement): HTMLElement {
    console.log("HERE");
    const container = document.createElement("div");
    const input = document.createElement("input");
    const label = document.createElement("label");

    container.appendChild(label);
    container.appendChild(input);
    container.appendChild(hole);

    label.textContent = "I declare that I provided my own answers ";

    input.type = "checkbox";
    input.value = "" + state.checked;
    input.addEventListener("change", () => {
      this.state.checked = input.checked;
      if (this.state.checked) {
        this.setCodeContent("Yes.");
      } else {
        this.setCodeContent("...");
      }
    });

    return container;
  }

  setCodeContent(_str: string) {
    // this.info.view
    // this.getPos()/
    // this.info.node.maybeChild(1)?.text;
    // console.log(this.info.node.maybeChild(1));
    const pos = this.getPos();
    if (pos === undefined) return;

    const code = this.node.maybeChild(1);
    if (!code) return;

    const childPos = pos + 2;

    const from = childPos + 1;
    const to = childPos + code.nodeSize - 1;

    const tr = this.tr.replaceWith(from, to, this.view.state.schema.text(_str));

    this.dispatchTransaction(tr);
  }

  initState(): OwnAnswerState {
    return {
      checked: false,
    };
  }

  updateState(): void {
    throw new Error("Method not implemented.");
  }
  updateView(): void {
    throw new Error("Method not implemented.");
  }
}

type VariableInputState = {
  nr: number;
  varname: string;
};

class VariableInputContainerWidget extends ContainerWidget<VariableInputState> {
  protected createView(
    state: VariableInputState,
    hole: HTMLElement,
  ): HTMLElement {
    const container = document.createElement("div");
    const input = document.createElement("input");
    const label = document.createElement("label");

    container.appendChild(label);
    container.appendChild(input);
    container.appendChild(hole);

    label.textContent = state.varname;

    input.type = "number";
    input.value = "" + state.nr;
    input.addEventListener("change", () => {
      this.state.nr = Number(input.value);
      this.setCodeContent(
        "Definition " + this.state.varname + " := " + this.state.nr + ".",
      );
    });

    return container;
  }

  setCodeContent(_str: string) {
    // this.info.view
    // this.getPos()/
    // this.info.node.maybeChild(1)?.text;
    // console.log(this.info.node.maybeChild(1));
    const pos = this.getPos();
    if (pos === undefined) return;

    const code = this.node.maybeChild(1);
    if (!code) return;

    const childPos = pos + 2;

    const from = childPos + 1;
    const to = childPos + code.nodeSize - 1;

    const tr = this.tr.replaceWith(from, to, this.view.state.schema.text(_str));

    this.dispatchTransaction(tr);
  }

  initState(node: Node): VariableInputState {
    const nodeContent = node.textContent;
    console.log("HELLO YES YES", nodeContent);
    const regex = /Definition\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([0-9]+)\./g;
    const match = regex.exec(nodeContent);
    console.log(match);
    if (match === null) {
      return { nr: 0, varname: "unkown" };
    }
    return {
      nr: Number(match[2]),
      varname: match[1],
    };
  }

  updateState(): void {
    throw new Error("Method not implemented.");
  }
  updateView(): void {
    throw new Error("Method not implemented.");
  }
}

class VariableInputWidget extends TextWidget<VariableInputState> {
  initState(nodeContent: string): VariableInputState {
    // /^\s*Definition\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([0-9]+)\.\s*$/

    const regex = /Definition\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([0-9]+)\./g;
    const match = regex.exec(nodeContent);
    console.log(match);
    if (match === null) {
      return { nr: 0, varname: "unkown" };
    }
    return {
      nr: Number(match[2]),
      varname: match[1],
    };
  }

  updateState(): void {
    throw new Error("Method not implemented.");
  }

  protected createView(state: VariableInputState): HTMLElement {
    const container = document.createElement("div");
    const input = document.createElement("input");
    const label = document.createElement("label");
    // const hole = document.createElement("div");

    container.appendChild(label);
    container.appendChild(input);
    // container.appendChild(hole);

    // this.contentDOM = hole;

    label.textContent = state.varname;

    input.type = "number";
    input.value = "" + state.nr;
    input.addEventListener("change", () => {
      this.state.nr = Number(input.value);
      this.setContent(
        "\n```coq\nDefinition " +
          this.state.varname +
          " := " +
          this.state.nr +
          ".\n```\n",
      );
    });

    return container;
  }

  updateView(): void {
    throw new Error("Method not implemented.");
  }
}

type LeanWidgetState = {
  id: string;
  container: HTMLElement;
  reactRoot: Root;
};

function leanWidget(leanWidgetManager: LeanWidgetManager) {
  class leanWidgetClass extends TextWidget<LeanWidgetState> {
    protected createView(state: LeanWidgetState): HTMLElement {
      const p = document.createElement("p");
      const pmPos = this.getPos();
      if (pmPos === undefined) {
        throw new Error("AAAAH");
      }
      const textPos = this.pmIndexToTextOffset(pmPos);
      p.innerText = `Lean widget with id: ${state.id} at pos ${textPos}`;
      state.container.appendChild(p);
      this.queryJsCode();
      return state.container;
    }

    initState(nodeContent: string): LeanWidgetState {
      const container = document.createElement("div");
      const root = createRoot(container);
      const re =
        /#widget[ \t]+(?<WidgetId>[A-Za-z_][A-Za-z0-9_']*)(?:[ \t]+with[ \t]+\{[^\n]*\})?[ \t]*(?=\n|$)/;
      const match = nodeContent.match(re);
      if (match) {
        return {
          id: match.groups?.WidgetId ?? "undefined",
          container,
          reactRoot: root,
        };
      }
      return { id: "undefined", container, reactRoot: root };
    }

    async instantiate(data: { jsSource: string; props: any }) {
      const blob = new Blob([data.jsSource], {
        type: "text/javascript",
      });

      const url = URL.createObjectURL(blob);

      try {
        const module = await import(url);

        return React.createElement(module.default, data.props);
      } finally {
        URL.revokeObjectURL(url);
      }
    }

    async queryJsCode() {
      setTimeout(async () => {
        const pos = this.getPos() ?? -1;
        const textPos = this.pmIndexToTextOffset(pos);
        // leanWidgetManager.rpcReq(
        //   textPos,
        //   "Lean.Widget.getWidgets",
        //   {},
        //   textPos,
        // );
        console.log("HELLO");
        const resp = await leanWidgetManager.requestWidgetAt(
          textPos,
          this.state.id,
        );

        console.log("WOOOOOOO we got the jsSource in the widget");
        console.log(resp);
        const test = await this.instantiate(resp);
        this.state.reactRoot.render(test);
        // this.state.reactRoot.render(
        // React.createElement(DynamicComponent, {
        //   hash: val.jsHash,
        //   props: val.props,
        // }),
        // React.createElement
        // );
        // });
      }, 1000);
    }
  }
  return leanWidgetClass;
}

/**
 * Very basic representation of the acquirable VSCodeApi.
 * At least supports `postMessage(message: Message)`.
 */
interface VSCodeAPI {
  postMessage: (message: Message) => void;
}

function createConfiguration(
  format: FileFormat,
  codeAPI: VSCodeAPI,
  editorRef: { current?: WaterproofEditor },
  initialValues: InitialValues,
  leanWidgetManager: LeanWidgetManager,
) {
  let formatConf: Pick<
    WaterproofEditorConfig,
    | "completions"
    | "documentConstructor"
    | "toMarkdown"
    | "markdownName"
    | "tagConfiguration"
    | "languageConfig"
    | "disableMarkdownFeatures"
    | "serializer"
    | "templates"
    | "menubarEntries"
    | "emptyCodePlaceholders"
  >;

  // Set format-specific configuration
  switch (format) {
    case FileFormat.MarkdownV:
      formatConf = {
        completions: waterproofTactics,
        documentConstructor: (doc) => markdown.parse(doc, { language: "coq" }),
        toMarkdown: defaultToMarkdown,
        markdownName: "Markdown",
        templates: {
          example: "Example example: True.\nProof.\n\nQed.",
          exercise: {
            statement: "Lemma exercise: True.\nProof.",
            closing: "Qed.",
          },
          containerOpenTag: "",
        },
        tagConfiguration: markdown.configuration("coq"),
        languageConfig: {
          highlightDark: langWp.highlight_dark,
          highlightLight: langWp.highlight_light,
          languageSupport: langWp.waterproof(),
        },
        emptyCodePlaceholders: {
          general: "Empty code cell",
          inInput: "(* Type your proof here *)",
        },
      };
      break;
    case FileFormat.RegularV:
      formatConf = {
        completions: rocqTactics,
        documentConstructor: vFileParser,
        toMarkdown: rocqdocToMarkdown,
        markdownName: "Rocq doc",
        templates: {
          example: "",
          exercise: { statement: "", closing: "" },
          containerOpenTag: "",
        },
        tagConfiguration: tagConfigurationV,
        disableMarkdownFeatures: ["code"],
        languageConfig: {
          languageSupport: langRocq.rocq(),
          highlightDark: langRocq.highlight_dark,
          highlightLight: langRocq.highlight_light,
        },
        emptyCodePlaceholders: {
          general: "Empty code cell",
          inInput: "(* Type your proof here *)",
        },
      };
      break;
    // Yalep files share the Lean configuration, only the tactics completions
    // differ (overridden after this switch).
    case FileFormat.Yalep:
    case FileFormat.Lean:
      formatConf = {
        completions: leanTactics,
        documentConstructor: topLevelBlocksLean,
        toMarkdown: versoMarkdownToMarkdown,
        markdownName: "Markdown",
        templates: {
          example:
            'Example "example"\nGiven:\nAssume:\nConclusion:\nProof:\n\nQED',
          exercise: {
            statement:
              'Exercise "exercise"\nGiven:\nAssume:\nConclusion:\nProof:',
            closing: "QED",
          },
          containerOpenTag: "multilean",
        },
        tagConfiguration: tagConfigurationLean,
        serializer: new LeanSerializer(),
        languageConfig: {
          highlightDark: langVerbose.highlight_dark,
          highlightLight: langVerbose.highlight_light,
          languageSupport: langVerbose.verbose(),
        },
        emptyCodePlaceholders: {
          general: "Empty code cell",
          inInput: "-- Type your proof here",
        },
        menubarEntries: [
          {
            title: "M...",
            hoverText: "Wrap selection in a container (groups math evaluation)",
            callback: () => {
              editorRef.current?.executeProsemirrorCommand(
                wrapInContainer(tagConfigurationLean, "multilean"),
              );
            },
            isActive: (state) =>
              wrapInContainer(tagConfigurationLean, "multilean")(
                state,
                undefined,
              ),
            buttonVisibility: { teacherModeOnly: true },
          },
        ],
      };
      break;
  }

  // Yalep files use the Lean configuration but with Yalep-specific tactics.
  if (format === FileFormat.Yalep) {
    formatConf.completions = yalepTactics;
  }

  // Create the WaterproofEditorConfig object
  const cfg: WaterproofEditorConfig = {
    // Include format-specific configuration
    ...formatConf,

    sendViewPortHints: true,
    symbols: symbols,
    widgets: {
      text: { leanWidget: leanWidget(leanWidgetManager) },
    },
    api: {
      executeHelp() {
        codeAPI.postMessage({
          type: MessageType.command,
          body: { command: "Help.", time: new Date().getTime() },
        });
      },
      executeCommand(command: string, time: number) {
        codeAPI.postMessage({
          type: MessageType.command,
          body: { command, time },
        });
      },
      editorReady() {
        codeAPI.postMessage({ type: MessageType.editorReady });
      },
      documentChange(change) {
        codeAPI.postMessage({ type: MessageType.docChange, body: change });
      },
      applyStepError(errorMessage) {
        codeAPI.postMessage({
          type: MessageType.applyStepError,
          body: errorMessage,
        });
      },
      cursorChange(cursorPosition) {
        codeAPI.postMessage({
          type: MessageType.cursorChange,
          body: cursorPosition,
        });
      },
      viewportHint(start, end) {
        codeAPI.postMessage({
          type: MessageType.viewportHint,
          body: { start, end },
        });
      },
    },
    initialValues,
  };

  return cfg;
}

window.onload = () => {
  // Get HTML DOM elements
  const editorElement = document.querySelector<HTMLElement>("#editor");

  if (editorElement == null) {
    throw Error(
      "Editor element cannot be null (no element with id 'editor' found)",
    );
  }

  const codeAPI = acquireVsCodeApi() as VSCodeAPI;
  if (codeAPI == null) {
    throw Error("Could not acquire the vscode api.");
    // TODO: maybe sent some sort of test message?
  }
  const format = document.body.getAttribute("format") as FileFormat;

  // Create a ref so that menubar callbacks can dispatch commands after the editor is constructed.
  const editorRef: { current?: WaterproofEditor } = {};

  // Use the properties set by the extension on the editor element
  // to initialize the themestyle, showing of linenumbers, showing of
  // menu items and the teacher mode setting.
  const initialValues: {
    themeStyle: ThemeStyle;
    showLineNrs: boolean;
    showMenuItems: boolean;
    teacherMode: boolean;
  } = (() => {
    const themeStyle = editorElement.getAttribute("data-theme-kind");
    const showLineNrs = editorElement.getAttribute("data-show-line-nrs");
    const showMenuItems = editorElement.getAttribute("data-show-menu-items");
    const teacherMode = editorElement.getAttribute("data-teacher-mode");
    if (themeStyle === null || showLineNrs === null || showMenuItems === null) {
      const errMsg =
        `Could not get one or more initial options from attributes, found the values: ` +
        `{themeStyle: "${themeStyle}"; showLineNrs: "${showLineNrs}"; showMenuItems: "${showMenuItems}"; ` +
        `teacherMode: "${teacherMode}"; }`;
      throw Error(errMsg);
    }

    // TODO: In the future we probably want to use the official 'data-vscode-theme-kind' on <body>.
    const themeValue =
      themeStyle === "dark" ? ThemeStyle.Dark : ThemeStyle.Light;
    const lineNrsValue = showLineNrs === "true" ? true : false;
    const menuItemsValue = showMenuItems === "true" ? true : false;
    const teacherModeValue = teacherMode === "true" ? true : false;

    return {
      themeStyle: themeValue,
      showLineNrs: lineNrsValue,
      showMenuItems: menuItemsValue,
      teacherMode: teacherModeValue,
    };
  })();

  const leanWidgetManager = new LeanWidgetManager(codeAPI.postMessage);

  // Create the editor, passing it the vscode api and the editor and content HTML elements.
  const cfg = createConfiguration(
    format,
    codeAPI,
    editorRef,
    initialValues,
    leanWidgetManager,
  );

  const editor = new WaterproofEditor(editorElement, cfg);
  editorRef.current = editor;

  //@ts-expect-error For now, expose editor in the window. Allows for calling editorInstance methods via the debug console.
  window.editorInstance = editor;

  // Register event listener for communication between extension and editor
  window.addEventListener("message", (event: MessageEvent<Message>) => {
    const msg = event.data;

    handleEditorMessage(editor, msg, leanWidgetManager);
  });

  // Start the editor
  codeAPI.postMessage({ type: MessageType.ready });
};
